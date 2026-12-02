#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Ultra-fast RW3+ and RW3+- evaluator specialized for m <= 16, n = 4 (MN <= 64, N <= 45)
struct FastEval {
    int m, n, MN;
    vector<int> fixed_cells;
    uint64_t fixed_mask = 0;

    // Precompute genuine rectangles: (p, q, u, v)
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;

    void init(int M, int N, const vector<int> &sing) {
        m = M; n = N; MN = M * N;
        fixed_cells = sing;
        fixed_mask = 0;
        for (int a : sing) fixed_mask |= (1ULL << a);
        rects.clear();
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int c1 = 0; c1 < n; ++c1)
                    for (int c2 = c1 + 1; c2 < n; ++c2)
                        rects.push_back({
                            (uint8_t)(r1*n+c1), (uint8_t)(r2*n+c2),
                            (uint8_t)(r1*n+c2), (uint8_t)(r2*n+c1)
                        });
    }

    // Fast RW3+ check using 64-bit bitmasks for orthogonality!
    bool check_rw3plus(const vector<pair<int,int>> &pairs) const {
        uint64_t occ = fixed_mask;
        int partner[64];
        int pair_of[64];
        memset(partner, -1, sizeof(partner));
        memset(pair_of, -1, sizeof(pair_of));
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i) {
            int a = pairs[i].first, b = pairs[i].second;
            occ |= (1ULL << a) | (1ULL << b);
            partner[a] = b; partner[b] = a;
            pair_of[a] = pair_of[b] = i;
        }

        int rep[64];
        for (int a = 0; a < MN; ++a) rep[a] = a;
        uint32_t pair_id_mask = 0;
        uint64_t orth[64];
        memset(orth, 0, sizeof(orth));

        auto merge_pair = [&](int pid) -> bool {
            if (pair_id_mask & (1U << pid)) return false;
            pair_id_mask |= (1U << pid);
            int a = pairs[pid].first, b = pairs[pid].second;
            int ra = rep[a], rb = rep[b];
            if (ra > rb) swap(ra, rb);
            rep[a] = rep[b] = ra;
            uint64_t diff = orth[rb] & ~orth[ra];
            if (diff) {
                orth[ra] |= diff;
                uint64_t tmp = diff;
                while (tmp) {
                    int c = __builtin_ctzll(tmp);
                    tmp &= tmp - 1;
                    orth[c] |= (1ULL << ra);
                }
            }
            return true;
        };

        auto add_orth = [&](int a, int b) -> bool {
            int ra = rep[a], rb = rep[b];
            uint64_t bm = (1ULL << rb);
            if (!(orth[ra] & bm)) {
                orth[ra] |= bm;
                orth[rb] |= (1ULL << ra);
                return true;
            }
            return false;
        };

        // Line rule
        for (int r = 0; r < m; ++r) {
            int base = r * n;
            for (int c1 = 0; c1 < n; ++c1) {
                int a = base + c1;
                if (!(occ & (1ULL << a))) continue;
                for (int c2 = c1 + 1; c2 < n; ++c2) {
                    int b = base + c2;
                    if (!(occ & (1ULL << b))) continue;
                    if (partner[a] == b) merge_pair(pair_of[a]);
                    else add_orth(a, b);
                }
            }
        }
        for (int c = 0; c < n; ++c) {
            for (int r1 = 0; r1 < m; ++r1) {
                int a = r1 * n + c;
                if (!(occ & (1ULL << a))) continue;
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    int b = r2 * n + c;
                    if (!(occ & (1ULL << b))) continue;
                    if (partner[a] == b) merge_pair(pair_of[a]);
                    else add_orth(a, b);
                }
            }
        }
        // Complementary pairs
        for (const auto &rc : rects) {
            if (partner[rc.p] == rc.q && partner[rc.u] == rc.v) {
                merge_pair(pair_of[rc.p]);
                merge_pair(pair_of[rc.u]);
            }
        }
        // Rectangle transfer fixed point
        bool changed = true;
        while (changed) {
            changed = false;
            for (const auto &rc : rects) {
                int p = rc.p, q = rc.q, u = rc.u, v = rc.v;
                bool op = (occ >> p) & 1, oq = (occ >> q) & 1;
                bool ou = (occ >> u) & 1, ov = (occ >> v) & 1;
                bool c1 = (!op || !oq) ? true : (partner[p] == q ? (rep[p] == rep[q]) : ((orth[rep[p]] >> rep[q]) & 1));
                bool c2 = (!ou || !ov) ? true : (partner[u] == v ? (rep[u] == rep[v]) : ((orth[rep[u]] >> rep[v]) & 1));
                if (c1 && !c2) {
                    if (partner[u] == v) { if (merge_pair(pair_of[u])) changed = true; }
                    else { if (add_orth(u, v)) changed = true; }
                } else if (c2 && !c1) {
                    if (partner[p] == q) { if (merge_pair(pair_of[p])) changed = true; }
                    else { if (add_orth(p, q)) changed = true; }
                }
            }
        }
        if (__builtin_popcount(pair_id_mask) != P) return false;
        uint64_t rep_mask = 0;
        for (int a = 0; a < MN; ++a) if (((occ >> a) & 1) && rep[a] == a) rep_mask |= (1ULL << a);
        uint64_t tmp = rep_mask;
        while (tmp) {
            int a = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            if ((orth[a] & rep_mask) != (rep_mask ^ (1ULL << a))) return false;
        }
        return true;
    }

    // Ultra-fast RW3+- check using weighted (parity) DSU!
    // NO vector<vector<int>> allocations per call!
    bool check_rw3signed(const vector<pair<int,int>> &pairs, bool *out_all_id = nullptr) const {
        uint64_t occ = fixed_mask;
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i) {
            occ |= (1ULL << pairs[i].first) | (1ULL << pairs[i].second);
        }

        // Stack-allocated DSU buffers (max V = 56*55/2 = 1540 for 14x4, 64*63/2 = 2016 for 16x4)
        constexpr int MAXV = 2048;
        int16_t par[MAXV];
        uint8_t pdist[MAXV]; // parity to parent
        uint8_t flags[MAXV]; // bit 0: grounded/odd, bit 1: sel_parity0, bit 2: sel_parity1

        uint32_t pair_id_mask = 0;
        int cls[64];

        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x;
            uint8_t tot = 0;
            while (par[r] != r) {
                tot ^= pdist[r];
                r = par[r];
            }
            // path compression
            int cur = x;
            uint8_t acc = tot;
            while (par[cur] != r) {
                int nxt = par[cur];
                uint8_t d = pdist[cur];
                par[cur] = r;
                pdist[cur] = acc;
                acc ^= d;
                cur = nxt;
            }
            p = tot;
            return r;
        };

        while (true) {
            int C = 0;
            memset(cls, -1, sizeof(cls));
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                int a = pairs[i].first, b = pairs[i].second;
                if (pair_id_mask & (1U << i)) {
                    cls[a] = cls[b] = C++;
                } else {
                    cls[a] = C++;
                    cls[b] = C++;
                }
            }
            int V = C * (C - 1) / 2;
            assert(V <= MAXV);
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };

            for (int v = 0; v < V; ++v) {
                par[v] = (int16_t)v;
                pdist[v] = 0;
                flags[v] = 0;
            }

            // Mark unresolved selected pairs (bit 1 = sel at parity 0 relative to itself)
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    int v = vid(cls[pairs[i].first], cls[pairs[i].second]);
                    sel_v[i] = v;
                    flags[v] |= 2;
                } else {
                    sel_v[i] = -1;
                }
            }

            // Line grounds
            for (int r = 0; r < m; ++r) {
                int base = r * n;
                for (int c1 = 0; c1 < n; ++c1) {
                    int a = base + c1;
                    if (!((occ >> a) & 1)) continue;
                    int ca = cls[a];
                    for (int c2 = c1 + 1; c2 < n; ++c2) {
                        int b = base + c2;
                        if (!((occ >> b) & 1)) continue;
                        int cb = cls[b];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (int c = 0; c < n; ++c) {
                for (int r1 = 0; r1 < m; ++r1) {
                    int a = r1 * n + c;
                    if (!((occ >> a) & 1)) continue;
                    int ca = cls[a];
                    for (int r2 = r1 + 1; r2 < m; ++r2) {
                        int b = r2 * n + c;
                        if (!((occ >> b) & 1)) continue;
                        int cb = cls[b];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }

            // Rectangles: grounds & sign-reversing edges (parity 1)
            for (const auto &rc : rects) {
                int p = rc.p, q = rc.q, u = rc.u, v = rc.v;
                bool a1 = ((occ >> p) & 1) && ((occ >> q) & 1) && (cls[p] != cls[q]);
                bool a2 = ((occ >> u) & 1) && ((occ >> v) & 1) && (cls[u] != cls[v]);
                if (a1 && a2) {
                    int v1 = vid(cls[p], cls[q]);
                    int v2 = vid(cls[u], cls[v]);
                    uint8_t p1, p2;
                    int r1 = find_root(v1, p1);
                    int r2 = find_root(v2, p2);
                    if (r1 == r2) {
                        if ((p1 ^ p2) == 0) flags[r1] |= 1; // odd cycle!
                    } else {
                        // Connect r2 under r1 with edge parity = p1 ^ p2 ^ 1
                        uint8_t ep = p1 ^ p2 ^ 1;
                        par[r2] = (int16_t)r1;
                        pdist[r2] = ep;
                        uint8_t f2 = flags[r2];
                        uint8_t new_f = (f2 & 1);
                        if (ep == 0) {
                            new_f |= (f2 & 6);
                        } else {
                            // swap bit 1 and bit 2
                            if (f2 & 2) new_f |= 4;
                            if (f2 & 4) new_f |= 2;
                        }
                        flags[r1] |= new_f;
                    }
                } else if (a1) {
                    uint8_t p1;
                    int r1 = find_root(vid(cls[p], cls[q]), p1);
                    flags[r1] |= 1;
                } else if (a2) {
                    uint8_t p2;
                    int r2 = find_root(vid(cls[u], cls[v]), p2);
                    flags[r2] |= 1;
                }
            }

            // Check newly forced selected pairs
            int newly_id = 0;
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    uint8_t pp;
                    int r = find_root(sel_v[i], pp);
                    uint8_t f = flags[r];
                    if ((f & 1) || ((f & 6) == 6)) {
                        pair_id_mask |= (1U << i);
                        newly_id++;
                    }
                }
            }

            if (newly_id == 0) {
                bool all_id = (__builtin_popcount(pair_id_mask) == P);
                if (out_all_id) *out_all_id = all_id;
                if (!all_id) return false;
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v) {
                        uint8_t f = flags[v];
                        if (!((f & 1) || ((f & 6) == 6))) return false;
                    }
                }
                return true;
            }
        }
    }
};

struct BaseType {
    array<int, 4> mult;
    vector<int> singletons;
    vector<int> free_cells;
    int m = 14, n = 4;
};

vector<BaseType> generate_14x4_bases() {
    vector<BaseType> out;
    for (int a0 = 0; a0 <= 8; ++a0)
      for (int a1 = a0; a1 <= 8 - a0; ++a1)
        for (int a2 = a1; a2 <= 8 - a0 - a1; ++a2) {
            int a3 = 8 - a0 - a1 - a2;
            if (a3 < a2) continue;
            BaseType bt;
            bt.mult = {a0, a1, a2, a3};
            vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
            for (int c = 0; c < 4; ++c)
                for (int k = 0; k < bt.mult[c]; ++k)
                    rows.push_back({c});
            vector<uint8_t> is_f(56, 0);
            for (int r = 0; r < 14; ++r)
                for (int c : rows[r]) {
                    bt.singletons.push_back(r * 4 + c);
                    is_f[r * 4 + c] = 1;
                }
            for (int a = 0; a < 56; ++a) if (!is_f[a]) bt.free_cells.push_back(a);
            out.push_back(bt);
        }
    return out;
}

int main(int argc, char **argv) {
    // Quick self-calibration of FastEval against 16x4 Prop 5.7
    {
        vector<vector<int>> rows = {
            {0,1}, {0,2}, {0,3}, {1,2}, {1,3}, {2,3},
            {2}, {2}, {3}, {3}, {3}, {3}, {3}, {3}, {3}, {3}
        };
        vector<int> sing;
        for (int r = 0; r < 16; ++r) for (int c : rows[r]) sing.push_back(r * 4 + c);
        FastEval fe; fe.init(16, 4, sing);
        vector<pair<int,int>> pairs = {
            {2,3}, {5,60}, {7,49}, {9,62}, {10,57}, {12,21}, {15,29},
            {16,50}, {18,61}, {24,31}, {25,48}, {27,28}, {32,38}, {33,40},
            {34,36}, {37,46}, {41,56}, {44,45}, {20,54}, {42,52}, {53,58}
        };
        assert(!fe.check_rw3plus(pairs));
        assert(fe.check_rw3signed(pairs));
        pairs[18] = {20, 42}; pairs[19] = {52, 58}; pairs[20] = {53, 54};
        assert(fe.check_rw3plus(pairs));
        assert(fe.check_rw3signed(pairs));
        cout << "FastEval calibrated OK!\n";
    }

    int max_restarts_per_base = (argc > 1) ? atoi(argv[1]) : 300;
    int node_budget_per_restart = (argc > 2) ? atoi(argv[2]) : 20000;

    auto bases = generate_14x4_bases();
    cout << "14x4 base types: " << bases.size() << "\n";

    // Step 1: Analyze all 15 base types (unary candidates, 2-pair incompatibilities)
    for (size_t bi = 0; bi < bases.size(); ++bi) {
        const auto &bt = bases[bi];
        FastEval fe;
        fe.init(14, 4, bt.singletons);
        int F = (int)bt.free_cells.size(); // 36
        vector<pair<int,int>> cands;
        for (int i = 0; i < F; ++i)
            for (int j = i + 1; j < F; ++j) {
                vector<pair<int,int>> one = {{bt.free_cells[i], bt.free_cells[j]}};
                if (fe.check_rw3plus(one)) cands.push_back(one[0]);
            }
        int C = (int)cands.size();
        // Count 2-pair RW3+- failures among disjoint candidate pairs
        int total_disj = 0, fail2 = 0;
        for (int i = 0; i < C; ++i) {
            for (int j = i + 1; j < C; ++j) {
                int a = cands[i].first, b = cands[i].second;
                int c = cands[j].first, d = cands[j].second;
                if (a == c || a == d || b == c || b == d) continue;
                total_disj++;
                vector<pair<int,int>> two = {cands[i], cands[j]};
                if (!fe.check_rw3signed(two)) fail2++;
            }
        }
        cout << "Base #" << setw(2) << bi << " (" << bt.mult[0] << "," << bt.mult[1]
             << "," << bt.mult[2] << "," << bt.mult[3] << "): cands=" << C
             << "/630, 2-pair fail=" << fail2 << "/" << total_disj
             << " (" << fixed << setprecision(1) << (100.0 * fail2 / max(1, total_disj)) << "%)\n";
    }

    // Step 2: Parallel randomized MRV + heredity search across all 15 bases!
    cout << "\nStarting 16-core randomized MRV heredity search for 14x4 (N=38, H=0)...\n" << flush;
    atomic<bool> found_any(false);

    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)bases.size(); ++bi) {
        const auto &bt = bases[bi];
        FastEval fe;
        fe.init(14, 4, bt.singletons);
        int F = (int)bt.free_cells.size(); // 36
        int cell_to_idx[56];
        memset(cell_to_idx, -1, sizeof(cell_to_idx));
        for (int i = 0; i < F; ++i) cell_to_idx[bt.free_cells[i]] = i;

        // Precompute unary candidates and per-cell adjacency
        vector<pair<int,int>> cands;
        vector<vector<int>> cell_cands(F);
        for (int i = 0; i < F; ++i)
            for (int j = i + 1; j < F; ++j) {
                vector<pair<int,int>> one = {{bt.free_cells[i], bt.free_cells[j]}};
                if (fe.check_rw3plus(one)) {
                    int cid = (int)cands.size();
                    cands.push_back(one[0]);
                    cell_cands[i].push_back(cid);
                    cell_cands[j].push_back(cid);
                }
            }
        int C = (int)cands.size();

        // Precompute 2-pair compatibility bitsets (using uint64_t array of length ceil(C/64))
        int W = (C + 63) / 64;
        vector<vector<uint64_t>> compat(C, vector<uint64_t>(W, 0));
        for (int i = 0; i < C; ++i) {
            int a = cands[i].first, b = cands[i].second;
            for (int j = i + 1; j < C; ++j) {
                int c = cands[j].first, d = cands[j].second;
                if (a == c || a == d || b == c || b == d) continue;
                vector<pair<int,int>> two = {cands[i], cands[j]};
                if (fe.check_rw3signed(two)) {
                    compat[i][j >> 6] |= (1ULL << (j & 63));
                    compat[j][i >> 6] |= (1ULL << (i & 63));
                }
            }
        }

        // Candidate endpoints in free-cell index 0..35
        vector<pair<int,int>> cand_idx(C);
        vector<int> cand_row1(C), cand_row2(C);
        for (int i = 0; i < C; ++i) {
            cand_idx[i] = {cell_to_idx[cands[i].first], cell_to_idx[cands[i].second]};
            cand_row1[i] = cands[i].first / 4;
            cand_row2[i] = cands[i].second / 4;
        }

        mt19937_64 rng(1234567ULL + bi * 999983ULL);
        int best_depth = 0;
        vector<pair<int,int>> best_sol;
        long long total_nodes = 0;

        for (int restart = 0; restart < max_restarts_per_base; ++restart) {
            int nodes_left = node_budget_per_restart;
            vector<pair<int,int>> cur_pairs;
            cur_pairs.reserve(18);
            uint64_t used_free = 0; // bitmask on 0..35
            vector<uint64_t> active_cands(W, ~0ULL);
            if (C % 64 != 0) active_cands[W - 1] = (1ULL << (C % 64)) - 1;

            // Row-pair counts for fast O(1) row-deletion pruning:
            // e_in(1) <= 1 (exact), e_in(2) <= 2 (from z_SL(12,4)=32!), e_in(3) <= 3 (from z_2A(11,4)=29!)
            int row_self[14] = {};
            int row_edge[14][14] = {};

            function<bool(int)> dfs = [&](int depth) -> bool {
                if (depth > best_depth) {
                    best_depth = depth;
                    best_sol = cur_pairs;
                }
                if (depth == 18) {
                    bool is_plus = fe.check_rw3plus(cur_pairs);
                    #pragma omp critical
                    {
                        found_any.store(true);
                        cout << "\n!!! FOUND 14x4 N=38 H=0 WITNESS on Base #" << bi
                             << " (" << bt.mult[0] << "," << bt.mult[1] << "," << bt.mult[2] << "," << bt.mult[3] << ")"
                             << " RW3+=" << is_plus << " RW3+-=1 !!!\n";
                        for (auto [a, b] : cur_pairs) cout << "(" << a << "," << b << ") ";
                        cout << "\n" << flush;
                    }
                    return true;
                }
                if (nodes_left-- <= 0) return false;
                total_nodes++;

                // Pick MRV unused free cell!
                int best_cell = -1;
                int best_deg = 10000;
                int tie_cnt = 0;
                int cands_for_best[64];
                int deg_for_cell[36];

                for (int u = 0; u < F; ++u) {
                    if ((used_free >> u) & 1) continue;
                    int deg = 0;
                    for (int cid : cell_cands[u]) {
                        if ((active_cands[cid >> 6] >> (cid & 63)) & 1) deg++;
                    }
                    deg_for_cell[u] = deg;
                    if (deg == 0) return false; // dead cell!
                    if (deg < best_deg) {
                        best_deg = deg;
                        best_cell = u;
                        tie_cnt = 1;
                    } else if (deg == best_deg) {
                        tie_cnt++;
                        if (rng() % tie_cnt == 0) best_cell = u;
                    }
                }

                // Collect active candidates incident to best_cell
                vector<int> choices;
                for (int cid : cell_cands[best_cell]) {
                    if ((active_cands[cid >> 6] >> (cid & 63)) & 1) choices.push_back(cid);
                }
                // Score / shuffle choices: slight preference for degenerate/complementary early or random
                shuffle(choices.begin(), choices.end(), rng);

                for (int cid : choices) {
                    int r1 = cand_row1[cid], r2 = cand_row2[cid];
                    // Quick row-deletion pruning:
                    if (r1 == r2) {
                        if (row_self[r1] >= 1) continue;
                        // Check e_in({r1, r}) <= 2 and e_in({r1, r, s}) <= 3
                        bool ok = true;
                        for (int r = 0; r < 14; ++r) {
                            if (r == r1) continue;
                            if (1 + row_self[r] + row_edge[r1][r] > 2) { ok = false; break; }
                        }
                        if (!ok) continue;
                    } else {
                        if (row_self[r1] + row_self[r2] + row_edge[r1][r2] + 1 > 2) continue;
                        bool ok = true;
                        for (int r3 = 0; r3 < 14; ++r3) {
                            if (r3 == r1 || r3 == r2) continue;
                            int e3 = row_self[r1] + row_self[r2] + row_self[r3]
                                   + row_edge[r1][r2] + 1 + row_edge[r1][r3] + row_edge[r2][r3];
                            if (e3 > 3) { ok = false; break; }
                        }
                        if (!ok) continue;
                    }

                    cur_pairs.push_back(cands[cid]);
                    bool rw_ok = (depth < 2) ? true : fe.check_rw3signed(cur_pairs);
                    if (!rw_ok) {
                        cur_pairs.pop_back();
                        continue;
                    }

                    // Update state
                    auto [u, v] = cand_idx[cid];
                    used_free |= (1ULL << u) | (1ULL << v);
                    if (r1 == r2) row_self[r1]++;
                    else { row_edge[r1][r2]++; row_edge[r2][r1]++; }

                    vector<uint64_t> prev_active = active_cands;
                    for (int w = 0; w < W; ++w) active_cands[w] &= compat[cid][w];

                    if (dfs(depth + 1)) return true;

                    active_cands.swap(prev_active);
                    if (r1 == r2) row_self[r1]--;
                    else { row_edge[r1][r2]--; row_edge[r2][r1]--; }
                    used_free ^= (1ULL << u) | (1ULL << v);
                    cur_pairs.pop_back();
                    if (nodes_left <= 0) break;
                }
                return false;
            };

            if (dfs(0)) break;
        }

        #pragma omp critical
        {
            cout << "Done Base #" << setw(2) << bi << " (" << bt.mult[0] << "," << bt.mult[1]
                 << "," << bt.mult[2] << "," << bt.mult[3] << "): best_depth=" << best_depth
                 << "/18, nodes=" << total_nodes << "\n" << flush;
        }
    }

    if (!found_any.load()) {
        cout << "\nNo witness found in randomized probe (best depths printed above).\n";
    }
    return 0;
}
