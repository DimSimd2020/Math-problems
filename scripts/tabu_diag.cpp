#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Diagnostic + Supercharged Tabu + Exact-3-swap Polish Hunter!
// Tests:
//   (A) 12x4 known UNSAT bases (baseline: what min unforced does UNSAT reach?)
//   (B) 16x4 known SAT bases (0,0,2,8), (0,0,1,9), (1,1,2,6) (how fast & reliably does it solve SAT?)
//   (C) 14x4 ALL 15 bases with 3-swap polish + col-deg + comp-pair seeding!

struct EvalT2 {
    int m, n, MN;
    vector<int> fixed_cells, free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    uint8_t unary_ok[64][64];

    void init(int M, int N, const vector<vector<int>> &row_fixed) {
        m = M; n = N; MN = M * N;
        fixed_cells.clear(); fixed_mask = 0;
        for (int r = 0; r < m; ++r)
            for (int c : row_fixed[r]) { int a = r*n+c; fixed_cells.push_back(a); fixed_mask |= (1ULL << a); }
        free_cells.clear();
        for (int a = 0; a < MN; ++a) if (!((fixed_mask >> a) & 1)) free_cells.push_back(a);
        rects.clear();
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int c1 = 0; c1 < n; ++c1)
                    for (int c2 = c1 + 1; c2 < n; ++c2)
                        rects.push_back({(uint8_t)(r1*n+c1),(uint8_t)(r2*n+c2),(uint8_t)(r1*n+c2),(uint8_t)(r2*n+c1)});
        memset(unary_ok, 0, sizeof(unary_ok));
        for (size_t i = 0; i < free_cells.size(); ++i)
            for (size_t j = i + 1; j < free_cells.size(); ++j) {
                int a = free_cells[i], b = free_cells[j];
                int r = a/n, c = a%n, s = b/n, d = b%n;
                bool ok = true;
                if (r != s && c != d && ((fixed_mask>>(r*n+d))&1) && ((fixed_mask>>(s*n+c))&1)) ok = false;
                if (ok) {
                    for (int t = 0; t < m && ok; ++t) {
                        if (t==r || t==s || !((fixed_mask>>(t*n+c))&1) || !((fixed_mask>>(t*n+d))&1)) continue;
                        for (int e = 0; e < n; ++e) {
                            if (e==c || e==d) continue;
                            if (((fixed_mask>>(t*n+e))&1) && ((fixed_mask>>(r*n+e))&1) && ((fixed_mask>>(s*n+e))&1)) { ok=false; break; }
                        }
                    }
                }
                unary_ok[a][b] = unary_ok[b][a] = ok ? 1 : 0;
            }
    }

    bool check_rw3plus_full(const vector<pair<int,int>> &pairs) const {
        int P = (int)pairs.size();
        int partner[64], pair_of[64];
        memset(partner, -1, sizeof(partner)); memset(pair_of, -1, sizeof(pair_of));
        for (int i = 0; i < P; ++i) {
            int a = pairs[i].first, b = pairs[i].second;
            partner[a]=b; partner[b]=a; pair_of[a]=pair_of[b]=i;
        }
        int rep[64]; for (int a = 0; a < MN; ++a) rep[a] = a;
        uint32_t idm = 0; uint64_t orth[64]; memset(orth, 0, sizeof(orth));
        auto merge_p = [&](int pid) -> bool {
            if (idm & (1U << pid)) return false;
            idm |= (1U << pid);
            int a = pairs[pid].first, b = pairs[pid].second;
            int ra = rep[a], rb = rep[b]; if (ra > rb) swap(ra, rb);
            rep[a] = rep[b] = ra;
            uint64_t diff = orth[rb] & ~orth[ra];
            if (diff) { orth[ra] |= diff; while (diff) { int c = __builtin_ctzll(diff); diff &= diff - 1; orth[c] |= (1ULL << ra); } }
            return true;
        };
        auto add_o = [&](int a, int b) -> bool {
            int ra = rep[a], rb = rep[b];
            if (!((orth[ra] >> rb) & 1)) { orth[ra] |= (1ULL << rb); orth[rb] |= (1ULL << ra); return true; }
            return false;
        };
        for (int r = 0; r < m; ++r)
            for (int c1 = 0; c1 < n; ++c1) for (int c2 = c1+1; c2 < n; ++c2) {
                int a = r*n+c1, b = r*n+c2; if (partner[a]==b) merge_p(pair_of[a]); else add_o(a,b);
            }
        for (int c = 0; c < n; ++c)
            for (int r1 = 0; r1 < m; ++r1) for (int r2 = r1+1; r2 < m; ++r2) {
                int a = r1*n+c, b = r2*n+c; if (partner[a]==b) merge_p(pair_of[a]); else add_o(a,b);
            }
        for (const auto &rc : rects)
            if (partner[rc.p]==rc.q && partner[rc.u]==rc.v) { merge_p(pair_of[rc.p]); merge_p(pair_of[rc.u]); }
        bool ch = true;
        while (ch) {
            ch = false;
            for (const auto &rc : rects) {
                int p=rc.p, q=rc.q, u=rc.u, v=rc.v;
                bool c1 = (partner[p]==q)?(rep[p]==rep[q]):((orth[rep[p]]>>rep[q])&1);
                bool c2 = (partner[u]==v)?(rep[u]==rep[v]):((orth[rep[u]]>>rep[v])&1);
                if (c1 && !c2) { if (partner[u]==v) { if (merge_p(pair_of[u])) ch=true; } else { if (add_o(u,v)) ch=true; } }
                else if (c2 && !c1) { if (partner[p]==q) { if (merge_p(pair_of[p])) ch=true; } else { if (add_o(p,q)) ch=true; } }
            }
        }
        if (__builtin_popcount(idm) != P) return false;
        uint64_t rmask = 0; for (int a = 0; a < MN; ++a) if (rep[a]==a) rmask |= (1ULL << a);
        uint64_t tmp = rmask;
        while (tmp) { int a = __builtin_ctzll(tmp); tmp &= tmp - 1; if ((orth[a]&rmask)!=(rmask^(1ULL<<a))) return false; }
        return true;
    }

    struct Score {
        int id_cnt, unforced_v, unforced_comps, bad_unary;
        int pair_freq[32];
        bool pass_signed, pass_plus;
    };

    Score eval_full(const vector<pair<int,int>> &pairs, bool compute_freq = false) const {
        Score sc{};
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i)
            if (!unary_ok[pairs[i].first][pairs[i].second]) sc.bad_unary++;
        constexpr int MAXV = 2048;
        int16_t par[MAXV]; uint8_t pdist[MAXV], flags[MAXV]; int16_t sz[MAXV];
        uint32_t idm = 0; int cls[64], cls_to_pair[64];
        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x; uint8_t tot = 0;
            while (par[r] != r) { tot ^= pdist[r]; r = par[r]; }
            int cur = x; uint8_t acc = tot;
            while (par[cur] != r) { int nxt = par[cur]; uint8_t d = pdist[cur]; par[cur] = r; pdist[cur] = acc; acc ^= d; cur = nxt; }
            p = tot; return r;
        };
        while (true) {
            int C = 0;
            for (int a : fixed_cells) { cls[a] = C; cls_to_pair[C] = -1; C++; }
            for (int i = 0; i < P; ++i) {
                int a = pairs[i].first, b = pairs[i].second;
                if (idm & (1U << i)) { cls[a] = cls[b] = C; cls_to_pair[C] = i; C++; }
                else { cls[a] = C; cls_to_pair[C] = i; C++; cls[b] = C; cls_to_pair[C] = i; C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int { if (x > y) swap(x, y); return x*(2*C-x-1)/2 + (y-x-1); };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; sz[v] = 1; }
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) { int v = vid(cls[pairs[i].first], cls[pairs[i].second]); sel_v[i] = v; flags[v] |= 2; }
                else sel_v[i] = -1;
            }
            for (int r = 0; r < m; ++r)
                for (int c1 = 0; c1 < n; ++c1) for (int c2 = c1+1; c2 < n; ++c2) {
                    int ca = cls[r*n+c1], cb = cls[r*n+c2]; if (ca != cb) flags[vid(ca, cb)] |= 1;
                }
            for (int c = 0; c < n; ++c)
                for (int r1 = 0; r1 < m; ++r1) for (int r2 = r1+1; r2 < m; ++r2) {
                    int ca = cls[r1*n+c], cb = cls[r2*n+c]; if (ca != cb) flags[vid(ca, cb)] |= 1;
                }
            for (const auto &rc : rects) {
                int ca1 = cls[rc.p], cb1 = cls[rc.q], ca2 = cls[rc.u], cb2 = cls[rc.v];
                bool a1 = (ca1 != cb1), a2 = (ca2 != cb2);
                if (a1 && a2) {
                    uint8_t p1, p2;
                    int r1 = find_root(vid(ca1, cb1), p1), r2 = find_root(vid(ca2, cb2), p2);
                    if (r1 == r2) { if ((p1^p2)==0) flags[r1] |= 8; }
                    else {
                        if (sz[r1] < sz[r2]) { swap(r1, r2); swap(p1, p2); }
                        uint8_t ep = p1^p2^1; par[r2] = (int16_t)r1; pdist[r2] = ep; sz[r1] += sz[r2];
                        uint8_t f2 = flags[r2], nf = f2 & 9;
                        if (ep == 0) nf |= (f2 & 6);
                        else { if (f2 & 2) nf |= 4; if (f2 & 4) nf |= 2; }
                        flags[r1] |= nf;
                    }
                } else if (a1) { uint8_t p1; flags[find_root(vid(ca1, cb1), p1)] |= 1; }
                else if (a2) { uint8_t p2; flags[find_root(vid(ca2, cb2), p2)] |= 1; }
            }
            int newly = 0;
            for (int i = 0; i < P; ++i) if (!(idm & (1U << i))) {
                uint8_t pp; int r = find_root(sel_v[i], pp);
                if ((flags[r] & 1) || (flags[r] & 8) || ((flags[r] & 6) == 6)) { idm |= (1U << i); newly++; }
            }
            if (newly == 0) {
                sc.id_cnt = __builtin_popcount(idm);
                for (int v = 0; v < V; ++v) if (par[v] == v) {
                    uint8_t f = flags[v];
                    if (!((f & 1) || (f & 8) || ((f & 6) == 6))) { sc.unforced_v += sz[v]; sc.unforced_comps++; }
                }
                if (compute_freq) {
                    for (int i = 0; i < P; ++i) if (!(idm & (1U << i))) sc.pair_freq[i] += 100;
                    if (sc.unforced_v > 0) {
                        int v = 0;
                        for (int x = 0; x < C; ++x) for (int y = x+1; y < C; ++y, ++v) {
                            uint8_t pp; int r = find_root(v, pp); uint8_t f = flags[r];
                            if (!((f & 1) || (f & 8) || ((f & 6) == 6))) {
                                if (cls_to_pair[x] >= 0) sc.pair_freq[cls_to_pair[x]]++;
                                if (cls_to_pair[y] >= 0) sc.pair_freq[cls_to_pair[y]]++;
                            }
                        }
                    }
                }
                sc.pass_signed = (sc.id_cnt == P && sc.unforced_v == 0);
                sc.pass_plus = sc.pass_signed ? check_rw3plus_full(pairs) : false;
                return sc;
            }
        }
    }
};

struct TabuRes {
    bool found_signed = false, found_plus = false;
    int best_id = 0, best_unforced = 999999;
    vector<pair<int,int>> best_pairs;
    uint64_t evals = 0; int restarts = 0;
};

static inline int npk(int a, int b) { if (a > b) swap(a, b); return (a << 6) | b; }

TabuRes run_tabu2(const EvalT2 &ev, double tlim, uint64_t seed) {
    auto t0 = chrono::steady_clock::now();
    int F = (int)ev.free_cells.size(), P = F / 2;
    mt19937_64 rng(seed);
    TabuRes global;
    auto obj_fn = [P](const EvalT2::Score &s) -> int {
        return 1000000*s.bad_unary + 2000*(P - s.id_cnt) + 10*s.unforced_v + 15*s.unforced_comps;
    };
    int tabu_until[4096];

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < tlim) {
        global.restarts++;
        memset(tabu_until, 0, sizeof(tabu_until));
        vector<int> perm = ev.free_cells;
        shuffle(perm.begin(), perm.end(), rng);
        vector<uint8_t> used(F, 0);
        vector<pair<int,int>> cur; cur.reserve(P);

        int want_deg = (int)(rng() % 4);
        for (int i = 0; i < F && want_deg > 0; ++i) {
            if (used[i]) continue;
            for (int j = i + 1; j < F; ++j) {
                bool same_line = (perm[i]/4 == perm[j]/4) || (perm[i]%4 == perm[j]%4);
                if (!used[j] && same_line && ev.unary_ok[perm[i]][perm[j]]) {
                    used[i]=used[j]=1; cur.push_back({perm[i],perm[j]}); want_deg--; break;
                }
            }
        }
        for (int i = 0; i < F; ++i) {
            if (used[i]) continue;
            int pick = -1;
            for (int j = i + 1; j < F; ++j) if (!used[j] && ev.unary_ok[perm[i]][perm[j]]) { pick = j; break; }
            if (pick == -1) for (int j = i + 1; j < F; ++j) if (!used[j]) { pick = j; break; }
            used[i]=used[pick]=1; cur.push_back({perm[i],perm[pick]});
        }

        auto cur_sc = ev.eval_full(cur, true);
        int cur_obj = obj_fn(cur_sc), best_local = cur_obj, stale = 0;
        global.evals++;

        for (int step = 1; step <= 450; ++step) {
            if (cur_sc.pass_signed && cur_sc.bad_unary == 0) {
                global.found_signed = true; global.found_plus = cur_sc.pass_plus;
                global.best_id = P; global.best_unforced = 0; global.best_pairs = cur;
                return global;
            }
            if (cur_sc.bad_unary == 0 && (cur_sc.id_cnt > global.best_id ||
                (cur_sc.id_cnt == global.best_id && cur_sc.unforced_v < global.best_unforced))) {
                global.best_id = cur_sc.id_cnt; global.best_unforced = cur_sc.unforced_v; global.best_pairs = cur;
            }

            // If we hit a tiny unforced <= 18 and stale >= 10, do EXHAUSTIVE 3-swap polish over (1 hot pair + 2 other pairs)!
            if (cur_sc.bad_unary == 0 && cur_sc.id_cnt == P && cur_sc.unforced_v <= 18 && stale == 12) {
                vector<int> hot;
                for (int p = 0; p < P; ++p) if (cur_sc.pair_freq[p] > 0) hot.push_back(p);
                int b3_obj = cur_obj;
                int bi=-1, bj=-1, bk=-1; pair<int,int> bni, bnj, bnk;
                // Check all 3-swaps with i in hot, j,k arbitrary (capped at 4000 evals)
                int checked = 0;
                for (int hi : hot) {
                    for (int j = 0; j < P && checked < 4000; ++j) if (j != hi) {
                        for (int k = j + 1; k < P && checked < 4000; ++k) if (k != hi) {
                            auto oi = cur[hi], oj = cur[j], ok = cur[k];
                            int pts[6] = {oi.first, oi.second, oj.first, oj.second, ok.first, ok.second};
                            // 8 pure 3-cycles of matchings on 6 elements:
                            static const int M3[8][6] = {
                                {0,2,1,4,3,5},{0,2,1,5,3,4},{0,3,1,4,2,5},{0,3,1,5,2,4},
                                {0,4,1,2,3,5},{0,4,1,3,2,5},{0,5,1,2,3,4},{0,5,1,3,2,4}
                            };
                            for (int m3 = 0; m3 < 8; ++m3) {
                                int a1=pts[M3[m3][0]], b1=pts[M3[m3][1]];
                                int a2=pts[M3[m3][2]], b2=pts[M3[m3][3]];
                                int a3=pts[M3[m3][4]], b3=pts[M3[m3][5]];
                                if (!ev.unary_ok[a1][b1] || !ev.unary_ok[a2][b2] || !ev.unary_ok[a3][b3]) continue;
                                cur[hi]={a1,b1}; cur[j]={a2,b2}; cur[k]={a3,b3};
                                checked++; global.evals++;
                                auto sc = ev.eval_full(cur, false);
                                int o = obj_fn(sc);
                                if (o < b3_obj) {
                                    b3_obj = o; bi=hi; bj=j; bk=k; bni={a1,b1}; bnj={a2,b2}; bnk={a3,b3};
                                    if (o == 0) {
                                        global.found_signed = true; global.found_plus = sc.pass_plus;
                                        global.best_id = P; global.best_unforced = 0; global.best_pairs = cur;
                                        return global;
                                    }
                                }
                            }
                            cur[hi]=oi; cur[j]=oj; cur[k]=ok;
                        }
                    }
                }
                if (bi >= 0) {
                    cur[bi]=bni; cur[bj]=bnj; cur[bk]=bnk;
                    cur_sc = ev.eval_full(cur, true);
                    cur_obj = obj_fn(cur_sc);
                    if (cur_obj < best_local) { best_local = cur_obj; stale = 0; }
                    continue;
                }
            }

            // Steepest descent over 2-swaps
            int best_move_obj = INT_MAX, best_i = -1, best_j = -1, best_mode = 0, ties = 0;
            bool restrict_hot = (cur_sc.bad_unary == 0 && cur_sc.id_cnt == P && cur_sc.unforced_v <= 60);
            int hot_cnt = 0; for (int p = 0; p < P; ++p) if (cur_sc.pair_freq[p] > 0) hot_cnt++;
            if (hot_cnt == 0) restrict_hot = false;

            for (int i = 0; i < P; ++i)
                for (int j = i + 1; j < P; ++j) {
                    if (restrict_hot && cur_sc.pair_freq[i] == 0 && cur_sc.pair_freq[j] == 0) continue;
                    auto oi = cur[i], oj = cur[j];
                    for (int mode = 0; mode < 2; ++mode) {
                        pair<int,int> ni = mode==0 ? make_pair(oi.first,oj.first) : make_pair(oi.first,oj.second);
                        pair<int,int> nj = mode==0 ? make_pair(oi.second,oj.second) : make_pair(oi.second,oj.first);
                        if (cur_sc.bad_unary == 0 && (!ev.unary_ok[ni.first][ni.second] || !ev.unary_ok[nj.first][nj.second])) continue;
                        bool is_tabu = (tabu_until[npk(ni.first,ni.second)] > step) || (tabu_until[npk(nj.first,nj.second)] > step);
                        cur[i]=ni; cur[j]=nj;
                        global.evals++;
                        auto sc = ev.eval_full(cur, false);
                        int o = obj_fn(sc);
                        cur[i]=oi; cur[j]=oj;
                        if (is_tabu && o >= best_local) continue;
                        if (o < best_move_obj) {
                            best_move_obj = o; best_i=i; best_j=j; best_mode=mode; ties=1;
                            if (o == 0) goto apply;
                        } else if (o == best_move_obj && (int)(rng() % (++ties)) == 0) {
                            best_i=i; best_j=j; best_mode=mode;
                        }
                    }
                }
        apply:
            if (best_i < 0) break;
            auto oi = cur[best_i], oj = cur[best_j];
            int ten = 7 + (int)(rng() % 9);
            tabu_until[npk(oi.first,oi.second)] = step + ten;
            tabu_until[npk(oj.first,oj.second)] = step + ten;
            if (best_mode==0) { cur[best_i]={oi.first,oj.first}; cur[best_j]={oi.second,oj.second}; }
            else { cur[best_i]={oi.first,oj.second}; cur[best_j]={oi.second,oj.first}; }
            cur_sc = ev.eval_full(cur, true);
            cur_obj = obj_fn(cur_sc);
            if (cur_obj < best_local) { best_local = cur_obj; stale = 0; } else stale++;
            if (stale >= 80) break;
            if ((step & 15) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= tlim) break;
        }
    }
    return global;
}

vector<vector<int>> make_4col_rows(const array<int,4> &mult) {
    vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int c = 0; c < 4; ++c) for (int k = 0; k < mult[c]; ++k) rows.push_back({c});
    return rows;
}

int main() {
    cout << "=== (A) 12x4 KNOWN UNSAT baseline (5s per base, 9 bases) ===\n" << flush;
    vector<array<int,4>> m12;
    for (int a0=0;a0<=6;++a0) for (int a1=a0;a1<=6-a0;++a1) for (int a2=a1;a2<=6-a0-a1;++a2) { int a3=6-a0-a1-a2; if(a3>=a2) m12.push_back({a0,a1,a2,a3}); }
    #pragma omp parallel for schedule(dynamic,1)
    for (int bi = 0; bi < (int)m12.size(); ++bi) {
        EvalT2 ev; ev.init(12, 4, make_4col_rows(m12[bi]));
        auto r = run_tabu2(ev, 5.0, 1111 + bi * 997);
        #pragma omp critical
        cout << "  12x4 (" << m12[bi][0] << "," << m12[bi][1] << "," << m12[bi][2] << "," << m12[bi][3]
             << "): id=" << r.best_id << "/15 unforced=" << r.best_unforced << " restarts=" << r.restarts << "\n" << flush;
    }

    cout << "\n=== (B) 16x4 KNOWN SAT across 6 diverse base types (8s each) ===\n" << flush;
    vector<array<int,4>> m16 = {{0,0,0,10},{0,0,1,9},{0,0,2,8},{0,1,2,7},{1,1,3,5},{2,2,3,3}};
    #pragma omp parallel for schedule(dynamic,1)
    for (int bi = 0; bi < (int)m16.size(); ++bi) {
        EvalT2 ev; ev.init(16, 4, make_4col_rows(m16[bi]));
        auto r = run_tabu2(ev, 8.0, 2222 + bi * 997);
        #pragma omp critical
        cout << "  16x4 (" << m16[bi][0] << "," << m16[bi][1] << "," << m16[bi][2] << "," << m16[bi][3]
             << "): id=" << r.best_id << "/21 unforced=" << r.best_unforced
             << " signed=" << r.found_signed << " plus=" << r.found_plus << " restarts=" << r.restarts << "\n" << flush;
    }

    cout << "\n=== (C) 14x4 ALL 15 base types with 3-swap polish (15s each) ===\n" << flush;
    vector<array<int,4>> m14;
    for (int a0=0;a0<=8;++a0) for (int a1=a0;a1<=8-a0;++a1) for (int a2=a1;a2<=8-a0-a1;++a2) { int a3=8-a0-a1-a2; if(a3>=a2) m14.push_back({a0,a1,a2,a3}); }
    #pragma omp parallel for schedule(dynamic,1)
    for (int bi = 0; bi < (int)m14.size(); ++bi) {
        EvalT2 ev; ev.init(14, 4, make_4col_rows(m14[bi]));
        auto r = run_tabu2(ev, 15.0, 3333 + bi * 997);
        #pragma omp critical
        {
            cout << "  14x4 (" << m14[bi][0] << "," << m14[bi][1] << "," << m14[bi][2] << "," << m14[bi][3]
                 << "): id=" << r.best_id << "/18 unforced=" << r.best_unforced
                 << " signed=" << r.found_signed << " plus=" << r.found_plus << " restarts=" << r.restarts << "\n";
            if (r.found_signed) {
                cout << "  !!! WITNESS 14x4 N=38 H=0 FOUND !!!\n  ";
                for (auto [a, b] : r.best_pairs) cout << "(" << a << "," << b << ") ";
                cout << "\n";
            }
            cout << flush;
        }
    }
    return 0;
}
