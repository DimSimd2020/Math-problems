#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Ultra-fast Guided SA + Exact 3/4/5-pair LNS witness hunter for H=0 Zarankiewicz displays!
// Calibrates on 16x4 (0,0,2,8) (21 pairs, H=0), then hunts all 15 base types of 14x4 (18 pairs, H=0)!

struct EvalLNS {
    int m, n, MN;
    vector<int> fixed_cells;
    vector<int> free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    uint8_t unary_ok[64][64];

    void init(int M, int N, const vector<vector<int>> &row_fixed) {
        m = M; n = N; MN = M * N;
        fixed_cells.clear();
        fixed_mask = 0;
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
        memset(partner, -1, sizeof(partner));
        memset(pair_of, -1, sizeof(pair_of));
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
        int bad_unary;
        int pair_freq[32]; // how many unforced vertices involve each pair (or +10 if pair unidentified)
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

struct HuntRes {
    bool found_signed = false;
    bool found_plus = false;
    int best_id = 0;
    int best_unforced = 999999;
    vector<pair<int,int>> best_pairs;
    uint64_t evals = 0;
};

// Recursively enumerate ALL unary-valid perfect matchings of pts[0..2k-1] and evaluate
struct ExactLNS {
    const EvalLNS &ev;
    vector<pair<int,int>> &cur;
    vector<int> idxs;
    vector<int> pts;
    int best_obj;
    EvalLNS::Score best_sc;
    vector<pair<int,int>> best_sub;
    uint64_t evals = 0;
    bool found = false;

    static int obj_fn(int P, const EvalLNS::Score &s) {
        return 100000 * s.bad_unary + 500 * (P - s.id_cnt) + 2 * s.unforced_v + 3 * s.unforced_comps;
    }

    void dfs(int mask, int depth) {
        if (found) return;
        int K = (int)idxs.size();
        if (depth == K) {
            evals++;
            auto sc = ev.eval_full(cur, false);
            int o = obj_fn((int)cur.size(), sc);
            if (o < best_obj) {
                best_obj = o;
                best_sc = sc;
                best_sub.resize(K);
                for (int t = 0; t < K; ++t) best_sub[t] = cur[idxs[t]];
                if (sc.pass_signed && sc.bad_unary == 0) found = true;
            }
            return;
        }
        int first = __builtin_ctz(mask);
        int rem = mask ^ (1 << first);
        int a = pts[first];
        int tmp = rem;
        while (tmp) {
            int second = __builtin_ctz(tmp);
            tmp &= tmp - 1;
            int b = pts[second];
            if (!ev.unary_ok[a][b]) continue;
            cur[idxs[depth]] = {a, b};
            dfs(rem ^ (1 << second), depth + 1);
            if (found) return;
        }
    }
};

HuntRes hunt_base(const EvalLNS &ev, double time_limit_sec, uint64_t seed) {
    auto t0 = chrono::steady_clock::now();
    int F = (int)ev.free_cells.size();
    int P = F / 2;
    mt19937_64 rng(seed);
    uniform_real_distribution<double> U(0.0, 1.0);
    HuntRes global;

    auto obj_fn = [P](const EvalLNS::Score &s) -> int {
        return 100000 * s.bad_unary + 500 * (P - s.id_cnt) + 2 * s.unforced_v + 3 * s.unforced_comps;
    };

    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < time_limit_sec) {
        // Initialize with random unary-valid matching containing 2-3 degenerate pairs + 1 complementary pair
        vector<int> perm = ev.free_cells;
        shuffle(perm.begin(), perm.end(), rng);
        vector<uint8_t> used(F, 0);
        vector<pair<int,int>> cur;
        cur.reserve(P);

        // Seed 1-3 row/col degenerate pairs
        int want_deg = (int)(rng() % 3) + 1;
        for (int i = 0; i < F && want_deg > 0; ++i) {
            if (used[i]) continue;
            for (int j = i + 1; j < F; ++j) {
                if (!used[j] && (perm[i]/4 == perm[j]/4) && ev.unary_ok[perm[i]][perm[j]]) {
                    used[i] = used[j] = 1; cur.push_back({perm[i], perm[j]}); want_deg--; break;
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
        global.evals++;

        int no_imp = 0;
        // Phase 1 + Phase 2 interleaved: Fast SA + Exact 3/4/5-pair LNS polish!
        for (int iter = 0; iter < 6000; ++iter) {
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

            // Every time we reach id_cnt == P and small unforced_v, run EXACT 4-pair or 5-pair LNS!
            if (cur_sc.bad_unary == 0 && cur_sc.id_cnt == P && cur_sc.unforced_v <= 50 && (no_imp >= 25 || iter % 80 == 0)) {
                // Sort pairs by problem frequency (with slight jitter)
                vector<pair<int,int>> order;
                for (int i = 0; i < P; ++i) order.push_back({cur_sc.pair_freq[i] * 10 + (int)(rng() % 15), i});
                sort(order.rbegin(), order.rend());
                int K = (cur_sc.unforced_v <= 24) ? 5 : 4;
                vector<int> idxs;
                for (int t = 0; t < K - 1; ++t) idxs.push_back(order[t].second);
                // Pick last pair either next hottest or random
                if (rng() & 1) idxs.push_back(order[K - 1].second);
                else {
                    int r;
                    do { r = rng() % P; } while (find(idxs.begin(), idxs.end(), r) != idxs.end());
                    idxs.push_back(r);
                }
                vector<int> pts;
                vector<pair<int,int>> backup;
                for (int id : idxs) { pts.push_back(cur[id].first); pts.push_back(cur[id].second); backup.push_back(cur[id]); }
                ExactLNS lns{ev, cur, idxs, pts, cur_obj, cur_sc, {}, 0, false};
                lns.dfs((1 << (2 * K)) - 1, 0);
                global.evals += lns.evals;
                if (lns.best_obj < cur_obj) {
                    for (int t = 0; t < K; ++t) cur[idxs[t]] = lns.best_sub[t];
                    cur_sc = ev.eval_full(cur, true);
                    cur_obj = obj_fn(cur_sc);
                    no_imp = 0;
                    continue;
                } else {
                    for (int t = 0; t < K; ++t) cur[idxs[t]] = backup[t];
                }
            }

            // Guided 2-swap / 3-swap Metropolis step with adaptive reheat!
            double T = (no_imp > 150) ? 18.0 : (cur_sc.id_cnt < P ? 40.0 : 4.0);
            // Pick i biased toward high pair_freq
            int i;
            vector<int> hot;
            for (int p = 0; p < P; ++p) if (cur_sc.pair_freq[p] > 0) hot.push_back(p);
            if (!hot.empty() && (rng() % 3 != 0)) i = hot[rng() % hot.size()];
            else i = rng() % P;

            int j = rng() % (P - 1); if (j >= i) j++;
            bool do3 = (rng() % 3 == 0);
            auto old_i = cur[i], old_j = cur[j];
            int k = -1; pair<int,int> old_k;

            if (!do3) {
                if (rng() & 1) { cur[i] = {old_i.first, old_j.first}; cur[j] = {old_i.second, old_j.second}; }
                else { cur[i] = {old_i.first, old_j.second}; cur[j] = {old_i.second, old_j.first}; }
                if (cur_sc.bad_unary == 0 && (!ev.unary_ok[cur[i].first][cur[i].second] || !ev.unary_ok[cur[j].first][cur[j].second])) {
                    cur[i] = old_i; cur[j] = old_j; continue;
                }
            } else {
                k = rng() % (P - 2);
                if (k >= min(i, j)) k++;
                if (k >= max(i, j)) k++;
                old_k = cur[k];
                int pts[6] = {old_i.first, old_i.second, old_j.first, old_j.second, old_k.first, old_k.second};
                for (int t = 5; t > 0; --t) swap(pts[t], pts[rng() % (t + 1)]);
                cur[i] = {pts[0], pts[1]}; cur[j] = {pts[2], pts[3]}; cur[k] = {pts[4], pts[5]};
                if (cur_sc.bad_unary == 0 &&
                    (!ev.unary_ok[cur[i].first][cur[i].second] ||
                     !ev.unary_ok[cur[j].first][cur[j].second] ||
                     !ev.unary_ok[cur[k].first][cur[k].second])) {
                    cur[i] = old_i; cur[j] = old_j; cur[k] = old_k; continue;
                }
            }

            global.evals++;
            auto new_sc = ev.eval_full(cur, false);
            int new_obj = obj_fn(new_sc);
            int d = new_obj - cur_obj;
            if (d <= 0 || U(rng) < exp(-(double)d / T)) {
                if (new_obj < cur_obj) no_imp = 0; else no_imp++;
                cur_sc = ev.eval_full(cur, true);
                cur_obj = new_obj;
            } else {
                cur[i] = old_i; cur[j] = old_j; if (do3) cur[k] = old_k;
                no_imp++;
            }
            if (no_imp > 600) break; // restart!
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
    double tlim = (argc > 1) ? atof(argv[1]) : 15.0;

    // 1. Calibrate on 16x4 (0,0,2,8) across 16 threads!
    {
        cout << "=== Calibrating Exact-LNS + Guided SA on 16x4 (0,0,2,8) (N=43, H=0) ===\n" << flush;
        EvalLNS ev; ev.init(16, 4, make_4col_rows({0,0,2,8}));
        atomic<int> solved(0);
        auto t0 = chrono::steady_clock::now();
        #pragma omp parallel for schedule(dynamic, 1)
        for (int t = 0; t < 16; ++t) {
            auto r = hunt_base(ev, 10.0, 424242ULL + t * 999983ULL);
            if (r.found_signed) {
                int s = ++solved;
                double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
                #pragma omp critical
                cout << "  [16x4 SOLVED #" << s << " on thread " << t << " in " << fixed << setprecision(2) << dt
                     << "s, evals=" << r.evals << "] RW3+-=" << r.found_signed << " RW3+=" << r.found_plus << "\n" << flush;
            } else {
                #pragma omp critical
                cout << "  [16x4 thread " << t << " missed: id=" << r.best_id << "/21 unforced=" << r.best_unforced
                     << " evals=" << r.evals << "]\n" << flush;
            }
        }
        cout << "  16x4 calibration solved: " << solved.load() << "/16 threads\n\n" << flush;
    }

    // 2. Unleash on ALL 15 base types of 14x4 (N=38, H=0)!
    vector<array<int,4>> mults;
    for (int a0 = 0; a0 <= 8; ++a0)
      for (int a1 = a0; a1 <= 8 - a0; ++a1)
        for (int a2 = a1; a2 <= 8 - a0 - a1; ++a2) {
            int a3 = 8 - a0 - a1 - a2;
            if (a3 < a2) continue;
            mults.push_back({a0, a1, a2, a3});
        }

    cout << "=== Hunting ALL 15 base types of 14x4 (N=38, H=0), tlim=" << tlim << "s per base ===\n" << flush;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)mults.size(); ++bi) {
        EvalLNS ev; ev.init(14, 4, make_4col_rows(mults[bi]));
        auto r = hunt_base(ev, tlim, 777777ULL + bi * 1000003ULL);
        #pragma omp critical
        {
            auto m = mults[bi];
            cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                 << "): best_id=" << r.best_id << "/18 unforced=" << r.best_unforced
                 << " signed=" << r.found_signed << " plus=" << r.found_plus
                 << " evals=" << r.evals << "\n";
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
