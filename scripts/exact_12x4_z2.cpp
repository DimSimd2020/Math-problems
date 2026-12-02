#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Ultra-fast 16-core exact DFS solver for 12x4 (both RW3+- verification AND 100% rigorous ACTUAL z_2(12,4)!)
// Uses:
// 1. Unary Theorem 5.1 (exact identities)
// 2. Ouyang-Qi z_2A deletion bounds:
//    - I(1 row) = 0  (z_2A(11,4) = 29 => ZERO row-degenerate pairs!)
//    - I(2 rows) <= 2 (z_2A(10,4) = 27)
//    - I(3 rows) <= 3 (z_2A(9,4) = 24)
//    - I(1 col) <= 3  (z_2A(12,3) = 24)
//    - I(2 cols) <= 4 (z_2A(12,2) = 13)
// 3. Exact 2-pair cuts:
//    - In RW3+- mode: ALL 2-pair RW3+- failures
//    - In ACTUAL z_2 mode: ONLY 2-pair failures with EXPLICIT SOS reduction:
//        (a) both pairs identified & ungrounded bip (Lebedev Thm 5.4)
//        (b) Case 1 (3x2 strip -> 6-to-5 identity)
//        (c) Case 2A (pair+pair 2x3 -> 8-to-7 identity)
//        (d) Case 2B (pair+sing 2x3 -> 9-to-8 identity)
//        [Case 2C (sing+sing 2x3) is KEPT!]
// 4. At depth k >= 3:
//    - In RW3+- mode: prune whenever RW3+- fails (returns 0 or -1)
//    - In ACTUAL z_2 mode: prune ONLY when RW3+- identifies ALL k pairs and fails (returns 0 => Thm 5.4 exact SOS reduction!).
//      When RW3+- stalls (returns -1), DO NOT PRUNE (keep exploring or record leaf/stall!).
// 5. Sound identical-untouched-row symmetry breaking (Lebedev Prop 9.1):
//    When branching on a free cell in an untouched identical singleton row, any two untouched identical rows are equivalent!

struct Exact12 {
    int m = 12, n = 4, MN = 48;
    array<int, 4> mult;
    vector<vector<int>> row_fixed;
    vector<int> fixed_cells, free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;

    vector<pair<int,int>> cands; // only unary-ok AND non-row-degenerate!
    int cand_id[48][48];
    vector<vector<int>> cell_cands;
    int W = 0;
    vector<vector<uint64_t>> compat_rw3pm;
    vector<vector<uint64_t>> compat_actual; // keeps Case 2C stalls!
    int row_of_pair[512][2]; // rows of a, b (distinct since I(1 row)=0)
    int col_of_pair[512][2]; // cols of a, b
    int row_sig[12]; // fixed col if singleton row, else -1 (pair row)

    // Returns:
    //  1 = passes RW3+-
    //  0 = fails RW3+- AND ALL pairs identified (=> EXACT SOS REDUCIBLE by Thm 5.4!)
    // -1 = fails RW3+- AND some pairs NOT identified (stall)
    int eval_signed_raw(const int *pair_ids, int P) const {
        uint64_t occ = fixed_mask;
        int pa[20], pb[20];
        for (int i = 0; i < P; ++i) {
            pa[i] = cands[pair_ids[i]].first;
            pb[i] = cands[pair_ids[i]].second;
            occ |= (1ULL << pa[i]) | (1ULL << pb[i]);
        }
        constexpr int MAXV = 1200;
        int16_t par[MAXV]; uint8_t pdist[MAXV], flags[MAXV];
        uint32_t idm = 0; int cls[48];
        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x; uint8_t tot = 0;
            while (par[r] != r) { tot ^= pdist[r]; r = par[r]; }
            int cur = x; uint8_t acc = tot;
            while (par[cur] != r) { int nxt = par[cur]; uint8_t d = pdist[cur]; par[cur] = r; pdist[cur] = acc; acc ^= d; cur = nxt; }
            p = tot; return r;
        };
        int r_cells[12][4], r_cnt[12] = {0};
        int c_cells[4][12], c_cnt[4] = {0};
        uint64_t tmp = occ;
        while (tmp) {
            int a = __builtin_ctzll(tmp); tmp &= tmp - 1;
            r_cells[a/4][r_cnt[a/4]++] = a;
            c_cells[a%4][c_cnt[a%4]++] = a;
        }
        while (true) {
            int C = 0;
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                if (idm & (1U << i)) cls[pa[i]] = cls[pb[i]] = C++;
                else { cls[pa[i]] = C++; cls[pb[i]] = C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int { if (x > y) swap(x, y); return x*(2*C-x-1)/2 + (y-x-1); };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; }
            int sel_v[20];
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) { int v = vid(cls[pa[i]], cls[pb[i]]); sel_v[i] = v; flags[v] |= 2; }
                else sel_v[i] = -1;
            }
            for (int r = 0; r < 12; ++r)
                for (int i = 0; i < r_cnt[r]; ++i) for (int j = i+1; j < r_cnt[r]; ++j) {
                    int ca = cls[r_cells[r][i]], cb = cls[r_cells[r][j]];
                    if (ca != cb) flags[vid(ca, cb)] |= 1;
                }
            for (int c = 0; c < 4; ++c)
                for (int i = 0; i < c_cnt[c]; ++i) for (int j = i+1; j < c_cnt[c]; ++j) {
                    int ca = cls[c_cells[c][i]], cb = cls[c_cells[c][j]];
                    if (ca != cb) flags[vid(ca, cb)] |= 1;
                }
            for (const auto &rc : rects) {
                bool o1 = ((occ>>rc.p)&1) && ((occ>>rc.q)&1);
                bool o2 = ((occ>>rc.u)&1) && ((occ>>rc.v)&1);
                bool a1 = o1 && cls[rc.p] != cls[rc.q];
                bool a2 = o2 && cls[rc.u] != cls[rc.v];
                if (a1 && a2) {
                    uint8_t p1, p2;
                    int r1 = find_root(vid(cls[rc.p], cls[rc.q]), p1);
                    int r2 = find_root(vid(cls[rc.u], cls[rc.v]), p2);
                    if (r1 == r2) { if ((p1^p2)==0) flags[r1] |= 1; }
                    else {
                        uint8_t ep = p1^p2^1; par[r2] = (int16_t)r1; pdist[r2] = ep;
                        uint8_t f2 = flags[r2], nf = f2 & 1;
                        if (ep == 0) nf |= (f2 & 6);
                        else { if (f2 & 2) nf |= 4; if (f2 & 4) nf |= 2; }
                        flags[r1] |= nf;
                    }
                } else if (a1) { uint8_t p1; flags[find_root(vid(cls[rc.p], cls[rc.q]), p1)] |= 1; }
                else if (a2) { uint8_t p2; flags[find_root(vid(cls[rc.u], cls[rc.v]), p2)] |= 1; }
            }
            int newly = 0;
            for (int i = 0; i < P; ++i) if (!(idm & (1U << i))) {
                uint8_t pp; int r = find_root(sel_v[i], pp);
                if ((flags[r] & 1) || ((flags[r] & 6) == 6)) { idm |= (1U << i); newly++; }
            }
            if (newly == 0) {
                if (__builtin_popcount(idm) < P) return -1;
                for (int v = 0; v < V; ++v) if (par[v] == v && !((flags[v] & 1) || ((flags[v] & 6) == 6))) return 0;
                return 1;
            }
        }
    }

    bool is_case_2C_stall(int i, int j) const {
        auto [a, b] = cands[i];
        auto [c, d] = cands[j];
        int r1=a/4, c1=a%4, r2=b/4, c2=b%4;
        int r3=c/4, c3=c%4, r4=d/4, c4=d%4;
        set<int> rs = {r1, r2, r3, r4};
        set<int> cs = {c1, c2, c3, c4};
        if (rs.size() != 2 || cs.size() != 3) return false;
        // Both rows must be singleton rows (not pair rows!)
        for (int r : rs) if (r < 6) return false;
        return true;
    }

    void init(const array<int,4> &mu) {
        mult = mu;
        row_fixed = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
        for (int r = 0; r < 6; ++r) row_sig[r] = -1;
        int rr = 6;
        for (int c = 0; c < 4; ++c)
            for (int k = 0; k < mu[c]; ++k) { row_fixed.push_back({c}); row_sig[rr++] = c; }
        fixed_cells.clear(); fixed_mask = 0;
        for (int r = 0; r < 12; ++r)
            for (int c : row_fixed[r]) { int a = r*4+c; fixed_cells.push_back(a); fixed_mask |= (1ULL << a); }
        free_cells.clear();
        for (int a = 0; a < 48; ++a) if (!((fixed_mask >> a) & 1)) free_cells.push_back(a);
        rects.clear();
        for (int r1 = 0; r1 < 12; ++r1)
            for (int r2 = r1 + 1; r2 < 12; ++r2)
                for (int c1 = 0; c1 < 4; ++c1)
                    for (int c2 = c1 + 1; c2 < 4; ++c2)
                        rects.push_back({(uint8_t)(r1*4+c1),(uint8_t)(r2*4+c2),(uint8_t)(r1*4+c2),(uint8_t)(r2*4+c1)});

        memset(cand_id, -1, sizeof(cand_id));
        cands.clear();
        cell_cands.assign(48, {});
        for (size_t i = 0; i < free_cells.size(); ++i) {
            for (size_t j = i + 1; j < free_cells.size(); ++j) {
                int a = free_cells[i], b = free_cells[j];
                if (a / 4 == b / 4) continue; // I(1 row) = 0 from z_2A(11,4) = 29!!
                int r=a/4, c=a%4, s=b/4, d=b%4;
                bool ok = true;
                if (r != s && c != d && ((fixed_mask>>(r*4+d))&1) && ((fixed_mask>>(s*4+c))&1)) ok = false;
                if (ok) {
                    for (int t = 0; t < 12 && ok; ++t) {
                        if (t==r || t==s || !((fixed_mask>>(t*4+c))&1) || !((fixed_mask>>(t*4+d))&1)) continue;
                        for (int e = 0; e < 4; ++e) {
                            if (e==c || e==d) continue;
                            if (((fixed_mask>>(t*4+e))&1) && ((fixed_mask>>(r*4+e))&1) && ((fixed_mask>>(s*4+e))&1)) { ok=false; break; }
                        }
                    }
                }
                if (ok) {
                    int id = (int)cands.size();
                    cands.push_back({a, b});
                    cand_id[a][b] = cand_id[b][a] = id;
                    cell_cands[a].push_back(id);
                    cell_cands[b].push_back(id);
                    row_of_pair[id][0] = r; row_of_pair[id][1] = s;
                    col_of_pair[id][0] = c; col_of_pair[id][1] = d;
                }
            }
        }
        int C = (int)cands.size();
        W = (C + 63) / 64;
        compat_rw3pm.assign(C, vector<uint64_t>(W, 0));
        compat_actual.assign(C, vector<uint64_t>(W, 0));
        int kept2C = 0;
        for (int i = 0; i < C; ++i) {
            auto [a, b] = cands[i];
            for (int j = i + 1; j < C; ++j) {
                auto [c, d] = cands[j];
                if (a==c || a==d || b==c || b==d) continue;
                int two[2] = {i, j};
                int res = eval_signed_raw(two, 2);
                if (res == 1) {
                    compat_rw3pm[i][j>>6] |= (1ULL << (j&63));
                    compat_rw3pm[j][i>>6] |= (1ULL << (i&63));
                    compat_actual[i][j>>6] |= (1ULL << (j&63));
                    compat_actual[j][i>>6] |= (1ULL << (i&63));
                } else if (res == -1 && is_case_2C_stall(i, j)) {
                    compat_actual[i][j>>6] |= (1ULL << (j&63));
                    compat_actual[j][i>>6] |= (1ULL << (i&63));
                    kept2C++;
                }
            }
        }
        (void)kept2C;
    }

    struct SearchStats {
        uint64_t nodes = 0;
        uint64_t leaves = 0;
        uint64_t stalls_seen = 0;
        uint64_t thm54_pruned = 0;
        uint64_t del_pruned = 0;
        vector<vector<pair<int,int>>> surviving_leaves;
    };

    // Fast DFS with MRV + row/col deletion bounds + identical-untouched-row symmetry!
    void dfs(int depth, uint64_t rem_mask, const vector<uint64_t> &avail,
             int *chosen, uint8_t row_pair_cnt[12][12], uint8_t col_pair_cnt[4][4],
             uint8_t col_deg_cnt[4], uint8_t row_touched[12],
             bool actual_mode, SearchStats &st, uint64_t node_limit) const {
        if (st.nodes >= node_limit) return;
        st.nodes++;

        if (depth == 15) {
            // Full matching reached!
            int r = eval_signed_raw(chosen, 15);
            if (r == 0) { st.thm54_pruned++; return; } // ALL ID + ungrounded bip => ACTUAL SOS REDUCIBLE!
            if (!actual_mode && r == -1) return;
            st.leaves++;
            if (st.surviving_leaves.size() < 20) {
                vector<pair<int,int>> lv;
                for (int i = 0; i < 15; ++i) lv.push_back(cands[chosen[i]]);
                st.surviving_leaves.push_back(move(lv));
            }
            return;
        }

        // MRV: pick remaining free cell with fewest available candidates
        int best_cell = -1, best_cnt = 9999;
        uint64_t tmp = rem_mask;
        while (tmp) {
            int a = __builtin_ctzll(tmp); tmp &= tmp - 1;
            int cnt = 0;
            for (int id : cell_cands[a]) if ((avail[id >> 6] >> (id & 63)) & 1) cnt++;
            if (cnt == 0) return; // dead end!
            if (cnt < best_cnt) { best_cnt = cnt; best_cell = a; if (cnt == 1) break; }
        }

        const auto &compat = actual_mode ? compat_actual : compat_rw3pm;
        int cell_r = best_cell / 4;

        // Sound identical untouched row symmetry:
        // Among all untouched singleton rows != cell_r with the same fixed col s,
        // they are mutually interchangeable; so we ONLY need to branch on the FIRST such row
        // (trying ALL free columns of that first row!).
        int first_untouched[4] = {-1, -1, -1, -1};
        for (int r = 6; r < 12; ++r) {
            if (r == cell_r || row_touched[r] > 0) continue;
            int s = row_sig[r];
            if (s >= 0 && first_untouched[s] == -1) first_untouched[s] = r;
        }

        for (int id : cell_cands[best_cell]) {
            if (!((avail[id >> 6] >> (id & 63)) & 1)) continue;
            auto [a, b] = cands[id];
            int other = (a == best_cell) ? b : a;
            int orow = other / 4;

            if (row_sig[orow] >= 0 && row_touched[orow] == 0) {
                int s = row_sig[orow];
                if (orow != first_untouched[s]) continue;
            }

            // Check Ouyang-Qi z_2A deletion bounds!
            int r0 = row_of_pair[id][0], r1 = row_of_pair[id][1];
            if (r0 > r1) swap(r0, r1);
            int c0 = col_of_pair[id][0], c1 = col_of_pair[id][1];
            if (c0 > c1) swap(c0, c1);

            // I(2 rows) <= 2 (since I(1 row) = 0, I({r0, r1}) = row_pair_cnt[r0][r1])
            if (row_pair_cnt[r0][r1] + 1 > 2) { st.del_pruned++; continue; }

            // I(3 rows) <= 3: check all third rows r2 != r0, r1!
            bool bad3 = false;
            for (int r2 = 0; r2 < 12; ++r2) {
                if (r2 == r0 || r2 == r1) continue;
                int a02 = (r0 < r2) ? row_pair_cnt[r0][r2] : row_pair_cnt[r2][r0];
                int a12 = (r1 < r2) ? row_pair_cnt[r1][r2] : row_pair_cnt[r2][r1];
                if (row_pair_cnt[r0][r1] + 1 + a02 + a12 > 3) { bad3 = true; break; }
            }
            if (bad3) { st.del_pruned++; continue; }

            // I(1 col) <= 3 and I(2 cols) <= 4!
            if (c0 == c1) {
                if (col_deg_cnt[c0] + 1 > 3) { st.del_pruned++; continue; }
                bool badc = false;
                for (int c2 = 0; c2 < 4; ++c2) if (c2 != c0) {
                    int cc = (c0 < c2) ? col_pair_cnt[c0][c2] : col_pair_cnt[c2][c0];
                    if (col_deg_cnt[c0] + 1 + col_deg_cnt[c2] + cc > 4) { badc = true; break; }
                }
                if (badc) { st.del_pruned++; continue; }
            } else {
                if (col_deg_cnt[c0] + col_deg_cnt[c1] + col_pair_cnt[c0][c1] + 1 > 4) { st.del_pruned++; continue; }
            }

            // Choose id!
            chosen[depth] = id;
            if (depth >= 2) {
                int evr = eval_signed_raw(chosen, depth + 1);
                if (evr == 0) { st.thm54_pruned++; continue; }
                if (evr == -1) {
                    if (!actual_mode) continue;
                    st.stalls_seen++;
                    // In actual_mode, DO NOT PRUNE stalls!
                }
            }

            // Update counts
            row_pair_cnt[r0][r1]++;
            if (c0 == c1) col_deg_cnt[c0]++; else col_pair_cnt[c0][c1]++;
            row_touched[r0]++; row_touched[r1]++;

            vector<uint64_t> navail(W);
            for (int w = 0; w < W; ++w) navail[w] = avail[w] & compat[id][w];
            uint64_t nrem = rem_mask ^ (1ULL << a) ^ (1ULL << b);

            dfs(depth + 1, nrem, navail, chosen, row_pair_cnt, col_pair_cnt, col_deg_cnt, row_touched,
                actual_mode, st, node_limit);

            row_pair_cnt[r0][r1]--;
            if (c0 == c1) col_deg_cnt[c0]--; else col_pair_cnt[c0][c1]--;
            row_touched[r0]--; row_touched[r1]--;
            if (st.nodes >= node_limit) return;
        }
    }
};

int main(int argc, char **argv) {
    bool actual_mode = (argc > 1 && string(argv[1]) == "actual");
    uint64_t node_limit = (argc > 2) ? strtoull(argv[2], nullptr, 10) : 5000000ULL;

    vector<array<int,4>> mults;
    for (int a0=0;a0<=6;++a0) for (int a1=a0;a1<=6-a0;++a1) for (int a2=a1;a2<=6-a0-a1;++a2) {
        int a3 = 6-a0-a1-a2; if (a3 >= a2) mults.push_back({a0,a1,a2,a3});
    }

    cout << "=== Exact 12x4 (N=33, H=0) DFS, mode=" << (actual_mode ? "ACTUAL_Z2" : "RW3+-")
         << ", node_limit=" << node_limit << " per base ===\n" << flush;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)mults.size(); ++bi) {
        auto t0 = chrono::steady_clock::now();
        Exact12 E; E.init(mults[bi]);
        uint64_t rem = 0;
        for (int a : E.free_cells) rem |= (1ULL << a);
        vector<uint64_t> avail(E.W, ~0ULL);
        int C = (int)E.cands.size();
        if (C % 64) avail[E.W - 1] = (1ULL << (C % 64)) - 1;
        int chosen[20];
        uint8_t rpc[12][12] = {0}, cpc[4][4] = {0}, cdc[4] = {0}, rt[12] = {0};
        Exact12::SearchStats st;
        E.dfs(0, rem, avail, chosen, rpc, cpc, cdc, rt, actual_mode, st, node_limit);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        #pragma omp critical
        {
            auto m = mults[bi];
            cout << "Base #" << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                 << ") cands=" << C
                 << " | " << (st.nodes >= node_limit ? "LIMIT" : "EXHAUSTED!")
                 << " nodes=" << st.nodes << " leaves=" << st.leaves
                 << " thm54=" << st.thm54_pruned << " del=" << st.del_pruned
                 << " stalls=" << st.stalls_seen
                 << " t=" << fixed << setprecision(2) << dt << "s\n" << flush;
        }
    }
    return 0;
}
