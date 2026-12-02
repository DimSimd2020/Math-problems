#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Guided Tabu Search over ALL hot 2-swaps + Mixed Hot/Random 4-pair LNS!
// Calibrates on 16x4 (0,0,2,8) (N=43, H=0), then hunts all 15 bases of 14x4 (N=38, H=0)!

struct EvalTabu {
    int m, n, MN;
    vector<int> fixed_cells;
    vector<int> free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    uint8_t unary_ok[64][64];

    void init(int M, int N, const vector<vector<int>> &row_fixed) {
        m = M; n = N; MN = M * N;
        fixed_cells.clear(); fixed_mask = 0;
        for (int r = 0; r < m; ++r)
            for (int c : row_fixed[r]) {
                int a = r * n + c;
                fixed_cells.push_back(a);
                fixed_mask |= (1ULL << a);
            }
        free_cells.clear();
        for (int a = 0; a < MN; ++a) if (!((fixed_mask >> a) & 1)) free_cells.push_back(a);
        rects.clear();
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int c1 = 0; c1 < n; ++c1)
                    for (int c2 = c1 + 1; c2 < n; ++c2)
                        rects.push_back({
                            (uint8_t)(r1*n+c1), (uint8_t)(r2*n+c2),
                            (uint8_t)(r1*n+c2), (uint8_t)(r2*n+c1)
                        });
        memset(unary_ok, 0, sizeof(unary_ok));
        for (size_t i = 0; i < free_cells.size(); ++i) {
            for (size_t j = i + 1; j < free_cells.size(); ++j) {
                int a = free_cells[i], b = free_cells[j];
                int r = a / n, c = a % n, s = b / n, d = b % n;
                bool ok = true;
                if (r != s && c != d) {
                    int u = r * n + d, v = s * n + c;
                    if (((fixed_mask >> u) & 1) && ((fixed_mask >> v) & 1)) ok = false;
                }
                if (ok) {
                    for (int t = 0; t < m && ok; ++t) {
                        if (t == r || t == s) continue;
                        if (!((fixed_mask >> (t*n + c)) & 1)) continue;
                        if (!((fixed_mask >> (t*n + d)) & 1)) continue;
                        for (int e = 0; e < n; ++e) {
                            if (e == c || e == d) continue;
                            if (((fixed_mask >> (t*n + e)) & 1) &&
                                ((fixed_mask >> (r*n + e)) & 1) &&
                                ((fixed_mask >> (s*n + e)) & 1)) { ok = false; break; }
                        }
                    }
                }
                unary_ok[a][b] = unary_ok[b][a] = ok ? 1 : 0;
            }
        }
    }

    bool check_rw3plus_full(const vector<pair<int,int>> &pairs) const {
        int P = (int)pairs.size();
        int partner[64], pair_of[64];
        memset(partner, -1, sizeof(partner)); memset(pair_of, -1, sizeof(pair_of));
        for (int i = 0; i < P; ++i) {
            int a = pairs[i].first, b = pairs[i].second;
            partner[a] = b; partner[b] = a; pair_of[a] = pair_of[b] = i;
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
        int id_cnt;
        int unforced_v;
        int unforced_comps;
        int ungrounded_odd_v;
        int bad_unary;
        int pair_freq[32];
        bool pass_signed;
        bool pass_plus;
    };

    Score eval_full(const vector<pair<int,int>> &pairs, bool compute_freq = false) const {
        Score sc{};
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i)
            if (!unary_ok[pairs[i].first][pairs[i].second]) sc.bad_unary++;

        constexpr int MAXV = 2048;
        int16_t par[MAXV]; uint8_t pdist[MAXV], flags[MAXV]; int16_t sz[MAXV];
        uint32_t idm = 0;
        int cls[64], cls_to_pair[64];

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
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; sz[v] = 1; }
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) { int v = vid(cls[pairs[i].first], cls[pairs[i].second]); sel_v[i] = v; flags[v] |= 2; }
                else sel_v[i] = -1;
            }
            for (int r = 0; r < m; ++r) {
                int base = r * n;
                for (int c1 = 0; c1 < n; ++c1) {
                    int ca = cls[base + c1];
                    for (int c2 = c1 + 1; c2 < n; ++c2) {
                        int cb = cls[base + c2];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (int c = 0; c < n; ++c) {
                for (int r1 = 0; r1 < m; ++r1) {
                    int ca = cls[r1 * n + c];
                    for (int r2 = r1 + 1; r2 < m; ++r2) {
                        int cb = cls[r2 * n + c];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (const auto &rc : rects) {
                int ca1 = cls[rc.p], cb1 = cls[rc.q];
                int ca2 = cls[rc.u], cb2 = cls[rc.v];
                bool a1 = (ca1 != cb1), a2 = (ca2 != cb2);
                if (a1 && a2) {
                    uint8_t p1, p2;
                    int r1 = find_root(vid(ca1, cb1), p1), r2 = find_root(vid(ca2, cb2), p2);
                    if (r1 == r2) { if ((p1 ^ p2) == 0) flags[r1] |= 8; }
                    else {
                        if (sz[r1] < sz[r2]) { swap(r1, r2); swap(p1, p2); }
                        uint8_t ep = p1 ^ p2 ^ 1;
                        par[r2] = (int16_t)r1; pdist[r2] = ep; sz[r1] += sz[r2];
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
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v) {
                        uint8_t f = flags[v];
                        bool forced = (f & 1) || (f & 8) || ((f & 6) == 6);
                        if (!forced) { sc.unforced_v += sz[v]; sc.unforced_comps++; }
                        else if (!(f & 1) && (f & 8)) sc.ungrounded_odd_v += sz[v];
                    }
                }
                if (compute_freq) {
                    for (int i = 0; i < P; ++i) if (!(idm & (1U << i))) sc.pair_freq[i] += 100;
                    if (sc.unforced_v > 0) {
                        int v = 0;
                        for (int x = 0; x < C; ++x)
                            for (int y = x + 1; y < C; ++y, ++v) {
                                uint8_t pp; int r = find_root(v, pp);
                                uint8_t f = flags[r];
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
    bool found_signed = false;
    bool found_plus = false;
    int best_id = 0;
    int best_unforced = 999999;
    vector<pair<int,int>> best_pairs;
    uint64_t evals = 0;
    int restarts = 0;
};

static inline int norm_pair_key(int a, int b) { if (a > b) swap(a, b); return (a << 6) | b; }

TabuRes run_tabu(const EvalTabu &ev, double time_limit_sec, uint64_t seed) {
    auto t0 = chrono::steady_clock::now();
    int F = (int)ev.free_cells.size();
    int P = F / 2;
    mt19937_64 rng(seed);
    TabuRes global;

    auto obj_fn = [P](const EvalTabu::Score &s) -> int {
        return 1000000 * s.bad_unary + 2000 * (P - s.id_cnt) + 10 * s.unforced_v + 15 * s.unforced_comps;
    };

    int tabu_until[4096];

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < time_limit_sec) {
        global.restarts++;
        memset(tabu_until, 0, sizeof(tabu_until));

        // Construct initial unary-valid matching with 1..3 degenerate pairs + 0..2 complementary pairs
        vector<int> perm = ev.free_cells;
        shuffle(perm.begin(), perm.end(), rng);
        vector<uint8_t> used(F, 0);
        vector<pair<int,int>> cur;
        cur.reserve(P);

        int want_deg = (int)(rng() % 4); // 0,1,2,3
        for (int i = 0; i < F && want_deg > 0; ++i) {
            if (used[i]) continue;
            for (int j = i + 1; j < F; ++j) {
                if (!used[j] && (perm[i]/4 == perm[j]/4) && ev.unary_ok[perm[i]][perm[j]]) {
                    used[i] = used[j] = 1; cur.push_back({perm[i], perm[j]}); want_deg--; break;
                }
            }
        }
        // Optionally seed 1 complementary pair
        if (rng() % 2 == 0) {
            bool seeded = false;
            for (int r1 = 0; r1 < ev.m && !seeded; ++r1) {
                int rr1 = (r1 + (int)(rng() % ev.m)) % ev.m;
                for (int r2 = rr1 + 1; r2 < ev.m && !seeded; ++r2) {
                    for (int c1 = 0; c1 < 4 && !seeded; ++c1)
                        for (int c2 = c1 + 1; c2 < 4 && !seeded; ++c2) {
                            int a = rr1*4+c1, b = r2*4+c2, u = rr1*4+c2, v = r2*4+c1;
                            if (!ev.unary_ok[a][b] || !ev.unary_ok[u][v]) continue;
                            int ia=-1, ib=-1, iu=-1, iv=-1;
                            for (int k = 0; k < F; ++k) if (!used[k]) {
                                if (perm[k]==a) ia=k; else if (perm[k]==b) ib=k;
                                else if (perm[k]==u) iu=k; else if (perm[k]==v) iv=k;
                            }
                            if (ia>=0 && ib>=0 && iu>=0 && iv>=0) {
                                used[ia]=used[ib]=used[iu]=used[iv]=1;
                                cur.push_back({a, b}); cur.push_back({u, v});
                                seeded = true;
                            }
                        }
                }
            }
        }
        for (int i = 0; i < F; ++i) {
            if (used[i]) continue;
            int pick = -1;
            for (int j = i + 1; j < F; ++j) if (!used[j] && ev.unary_ok[perm[i]][perm[j]]) { pick = j; break; }
            if (pick == -1) for (int j = i + 1; j < F; ++j) if (!used[j]) { pick = j; break; }
            used[i] = used[pick] = 1; cur.push_back({perm[i], perm[pick]});
        }

        auto cur_sc = ev.eval_full(cur, true);
        int cur_obj = obj_fn(cur_sc);
        int best_local_obj = cur_obj;
        int stale = 0;
        global.evals++;

        // Steepest-descent Tabu Search over ALL 2-swaps!
        for (int step = 1; step <= 400; ++step) {
            if (cur_sc.pass_signed && cur_sc.bad_unary == 0) {
                global.found_signed = true;
                global.found_plus = cur_sc.pass_plus;
                global.best_id = P;
                global.best_unforced = 0;
                global.best_pairs = cur;
                return global;
            }
            if (cur_sc.bad_unary == 0) {
                if (cur_sc.id_cnt > global.best_id ||
                    (cur_sc.id_cnt == global.best_id && cur_sc.unforced_v < global.best_unforced)) {
                    global.best_id = cur_sc.id_cnt;
                    global.best_unforced = cur_sc.unforced_v;
                    global.best_pairs = cur;
                }
            }

            // Evaluate ALL valid 2-swaps (or all 2-swaps involving a hot pair when id_cnt == P and unforced <= 60)
            int best_move_obj = INT_MAX;
            int best_i = -1, best_j = -1, best_mode = 0;
            int ties = 0;

            bool restrict_hot = (cur_sc.bad_unary == 0 && cur_sc.id_cnt == P && cur_sc.unforced_v <= 60);
            int hot_cnt = 0;
            for (int p = 0; p < P; ++p) if (cur_sc.pair_freq[p] > 0) hot_cnt++;
            if (hot_cnt == 0) restrict_hot = false;

            for (int i = 0; i < P; ++i) {
                for (int j = i + 1; j < P; ++j) {
                    if (restrict_hot && cur_sc.pair_freq[i] == 0 && cur_sc.pair_freq[j] == 0) continue;
                    auto old_i = cur[i], old_j = cur[j];
                    for (int mode = 0; mode < 2; ++mode) {
                        pair<int,int> ni = (mode == 0) ? make_pair(old_i.first, old_j.first) : make_pair(old_i.first, old_j.second);
                        pair<int,int> nj = (mode == 0) ? make_pair(old_i.second, old_j.second) : make_pair(old_i.second, old_j.first);
                        if (cur_sc.bad_unary == 0 && (!ev.unary_ok[ni.first][ni.second] || !ev.unary_ok[nj.first][nj.second])) continue;

                        bool is_tabu = (tabu_until[norm_pair_key(ni.first, ni.second)] > step) ||
                                       (tabu_until[norm_pair_key(nj.first, nj.second)] > step);
                        cur[i] = ni; cur[j] = nj;
                        global.evals++;
                        auto sc = ev.eval_full(cur, false);
                        int o = obj_fn(sc);
                        cur[i] = old_i; cur[j] = old_j;

                        // Aspiration: override tabu if strictly better than best_local_obj!
                        if (is_tabu && o >= best_local_obj) continue;
                        if (o < best_move_obj) {
                            best_move_obj = o; best_i = i; best_j = j; best_mode = mode; ties = 1;
                            if (o == 0) goto apply_move;
                        } else if (o == best_move_obj) {
                            ties++;
                            if ((int)(rng() % ties) == 0) { best_i = i; best_j = j; best_mode = mode; }
                        }
                    }
                }
            }

        apply_move:
            if (best_i < 0) break;
            auto old_i = cur[best_i], old_j = cur[best_j];
            int tenure = 7 + (int)(rng() % 9);
            tabu_until[norm_pair_key(old_i.first, old_i.second)] = step + tenure;
            tabu_until[norm_pair_key(old_j.first, old_j.second)] = step + tenure;
            if (best_mode == 0) {
                cur[best_i] = {old_i.first, old_j.first};
                cur[best_j] = {old_i.second, old_j.second};
            } else {
                cur[best_i] = {old_i.first, old_j.second};
                cur[best_j] = {old_i.second, old_j.first};
            }
            cur_sc = ev.eval_full(cur, true);
            cur_obj = obj_fn(cur_sc);
            if (cur_obj < best_local_obj) { best_local_obj = cur_obj; stale = 0; }
            else stale++;

            // Kick if stale for 40 steps: random 3-swap
            if (stale == 40) {
                int a = rng() % P, b = rng() % (P - 1); if (b >= a) b++;
                int c = rng() % (P - 2); if (c >= min(a,b)) c++; if (c >= max(a,b)) c++;
                int pts[6] = {cur[a].first, cur[a].second, cur[b].first, cur[b].second, cur[c].first, cur[c].second};
                for (int tries = 0; tries < 20; ++tries) {
                    for (int t = 5; t > 0; --t) swap(pts[t], pts[rng() % (t + 1)]);
                    if (ev.unary_ok[pts[0]][pts[1]] && ev.unary_ok[pts[2]][pts[3]] && ev.unary_ok[pts[4]][pts[5]]) {
                        cur[a]={pts[0],pts[1]}; cur[b]={pts[2],pts[3]}; cur[c]={pts[4],pts[5]};
                        cur_sc = ev.eval_full(cur, true);
                        cur_obj = obj_fn(cur_sc);
                        break;
                    }
                }
            }
            if (stale >= 110) break;
            if ((step & 15) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= time_limit_sec) break;
        }
    }
    return global;
}

vector<vector<int>> make_4col_rows(const array<int,4> &mult) {
    vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int c = 0; c < 4; ++c)
        for (int k = 0; k < mult[c]; ++k) rows.push_back({c});
    return rows;
}

int main(int argc, char **argv) {
    double tlim = (argc > 1) ? atof(argv[1]) : 25.0;

    // 1. Calibrate on 16x4 (0,0,2,8)!
    {
        cout << "=== Calibrating Steepest-Descent Tabu on 16x4 (0,0,2,8) (N=43, H=0) ===\n" << flush;
        EvalTabu ev; ev.init(16, 4, make_4col_rows({0,0,2,8}));
        atomic<int> solved(0);
        auto t0 = chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1)
        for (int t = 0; t < 16; ++t) {
            auto r = run_tabu(ev, 10.0, 12345ULL + t * 99991ULL);
            double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            #pragma omp critical
            {
                if (r.found_signed) {
                    solved++;
                    cout << "  [16x4 SOLVED! thread " << t << " in " << fixed << setprecision(2) << dt
                         << "s, restarts=" << r.restarts << " evals=" << r.evals
                         << "] RW3+-=" << r.found_signed << " RW3+=" << r.found_plus << "\n" << flush;
                } else {
                    cout << "  [16x4 thread " << t << " missed: id=" << r.best_id << "/21 unforced=" << r.best_unforced
                         << " restarts=" << r.restarts << " evals=" << r.evals << "]\n" << flush;
                }
            }
        }
        cout << "  16x4 Tabu calibration solved: " << solved.load() << "/16 threads!\n\n" << flush;
    }

    // 2. Unleash Tabu on ALL 15 base types of 14x4 (N=38, H=0)!
    vector<array<int,4>> mults;
    for (int a0 = 0; a0 <= 8; ++a0)
      for (int a1 = a0; a1 <= 8 - a0; ++a1)
        for (int a2 = a1; a2 <= 8 - a0 - a1; ++a2) {
            int a3 = 8 - a0 - a1 - a2;
            if (a3 < a2) continue;
            mults.push_back({a0, a1, a2, a3});
        }

    cout << "=== Tabu Hunting ALL 15 base types of 14x4 (N=38, H=0), tlim=" << tlim << "s ===\n" << flush;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)mults.size(); ++bi) {
        EvalTabu ev; ev.init(14, 4, make_4col_rows(mults[bi]));
        auto r = run_tabu(ev, tlim, 888888ULL + bi * 1000003ULL);
        #pragma omp critical
        {
            auto m = mults[bi];
            cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                 << "): best_id=" << r.best_id << "/18 unforced=" << r.best_unforced
                 << " signed=" << r.found_signed << " plus=" << r.found_plus
                 << " restarts=" << r.restarts << " evals=" << r.evals << "\n";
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
