#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct EvalSA {
    int m, n, MN;
    vector<int> fixed_cells;
    vector<int> free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    uint8_t unary_ok[64][64];

    void init(int M, int N, const vector<int> &sing) {
        m = M; n = N; MN = M * N;
        fixed_cells = sing;
        fixed_mask = 0;
        for (int a : sing) fixed_mask |= (1ULL << a);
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
        // Precompute exact unary Theorem 5.1 admissibility
        memset(unary_ok, 0, sizeof(unary_ok));
        for (size_t i = 0; i < free_cells.size(); ++i) {
            for (size_t j = i + 1; j < free_cells.size(); ++j) {
                int a = free_cells[i], b = free_cells[j];
                int r = a / n, c = a % n, s = b / n, d = b % n;
                bool ok = true;
                // (a) companion cells not both fixed
                if (r != s && c != d) {
                    int u = r * n + d, v = s * n + c;
                    if (((fixed_mask >> u) & 1) && ((fixed_mask >> v) & 1)) ok = false;
                }
                // (b) no fork: (t,e) in F with t notin {r,s}, e notin {c,d}
                // and (r,e),(s,e),(t,c),(t,d) all in F
                if (ok) {
                    for (int t = 0; t < m && ok; ++t) {
                        if (t == r || t == s) continue;
                        if (!((fixed_mask >> (t*n + c)) & 1)) continue;
                        if (!((fixed_mask >> (t*n + d)) & 1)) continue;
                        for (int e = 0; e < n; ++e) {
                            if (e == c || e == d) continue;
                            if (((fixed_mask >> (t*n + e)) & 1) &&
                                ((fixed_mask >> (r*n + e)) & 1) &&
                                ((fixed_mask >> (s*n + e)) & 1)) {
                                ok = false; break;
                            }
                        }
                    }
                }
                unary_ok[a][b] = unary_ok[b][a] = ok ? 1 : 0;
            }
        }
    }

    struct Score {
        int id_cnt;
        int unforced_v;
        int ungrounded_odd_v; // vertices in ungrounded odd comps (if all_id)
        int total_v;
        int bad_unary;
        bool pass_signed;
        bool pass_plus;
    };

    bool check_rw3plus_full(const vector<pair<int,int>> &pairs) const {
        int P = (int)pairs.size();
        int partner[64], pair_of[64];
        memset(partner, -1, sizeof(partner));
        memset(pair_of, -1, sizeof(pair_of));
        for (int i = 0; i < P; ++i) {
            int a = pairs[i].first, b = pairs[i].second;
            partner[a] = b; partner[b] = a;
            pair_of[a] = pair_of[b] = i;
        }
        int rep[64];
        for (int a = 0; a < MN; ++a) rep[a] = a;
        uint32_t idm = 0;
        uint64_t orth[64]; memset(orth, 0, sizeof(orth));

        auto merge_p = [&](int pid) -> bool {
            if (idm & (1U << pid)) return false;
            idm |= (1U << pid);
            int a = pairs[pid].first, b = pairs[pid].second;
            int ra = rep[a], rb = rep[b];
            if (ra > rb) swap(ra, rb);
            rep[a] = rep[b] = ra;
            uint64_t diff = orth[rb] & ~orth[ra];
            if (diff) {
                orth[ra] |= diff;
                while (diff) { int c = __builtin_ctzll(diff); diff &= diff - 1; orth[c] |= (1ULL << ra); }
            }
            return true;
        };
        auto add_o = [&](int a, int b) -> bool {
            int ra = rep[a], rb = rep[b];
            if (!((orth[ra] >> rb) & 1)) { orth[ra] |= (1ULL << rb); orth[rb] |= (1ULL << ra); return true; }
            return false;
        };
        for (int r = 0; r < m; ++r)
            for (int c1 = 0; c1 < n; ++c1)
                for (int c2 = c1 + 1; c2 < n; ++c2) {
                    int a = r*n+c1, b = r*n+c2;
                    if (partner[a] == b) merge_p(pair_of[a]); else add_o(a, b);
                }
        for (int c = 0; c < n; ++c)
            for (int r1 = 0; r1 < m; ++r1)
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    int a = r1*n+c, b = r2*n+c;
                    if (partner[a] == b) merge_p(pair_of[a]); else add_o(a, b);
                }
        for (const auto &rc : rects)
            if (partner[rc.p] == rc.q && partner[rc.u] == rc.v) { merge_p(pair_of[rc.p]); merge_p(pair_of[rc.u]); }
        bool ch = true;
        while (ch) {
            ch = false;
            for (const auto &rc : rects) {
                int p = rc.p, q = rc.q, u = rc.u, v = rc.v;
                bool c1 = (partner[p] == q) ? (rep[p] == rep[q]) : ((orth[rep[p]] >> rep[q]) & 1);
                bool c2 = (partner[u] == v) ? (rep[u] == rep[v]) : ((orth[rep[u]] >> rep[v]) & 1);
                if (c1 && !c2) {
                    if (partner[u] == v) { if (merge_p(pair_of[u])) ch = true; }
                    else { if (add_o(u, v)) ch = true; }
                } else if (c2 && !c1) {
                    if (partner[p] == q) { if (merge_p(pair_of[p])) ch = true; }
                    else { if (add_o(p, q)) ch = true; }
                }
            }
        }
        if (__builtin_popcount(idm) != P) return false;
        uint64_t rmask = 0;
        for (int a = 0; a < MN; ++a) if (rep[a] == a) rmask |= (1ULL << a);
        uint64_t tmp = rmask;
        while (tmp) {
            int a = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((orth[a] & rmask) != (rmask ^ (1ULL << a))) return false;
        }
        return true;
    }

    Score eval_full(const vector<pair<int,int>> &pairs) const {
        Score sc{};
        int P = (int)pairs.size();
        for (int i = 0; i < P; ++i)
            if (!unary_ok[pairs[i].first][pairs[i].second]) sc.bad_unary++;

        constexpr int MAXV = 2048;
        int16_t par[MAXV];
        uint8_t pdist[MAXV];
        uint8_t flags[MAXV]; // bit 0: grounded, bit 1: sel0, bit 2: sel1, bit 3: odd_cycle
        int16_t sz[MAXV];

        uint32_t pair_id_mask = 0;
        int cls[64];

        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x; uint8_t tot = 0;
            while (par[r] != r) { tot ^= pdist[r]; r = par[r]; }
            int cur = x; uint8_t acc = tot;
            while (par[cur] != r) {
                int nxt = par[cur]; uint8_t d = pdist[cur];
                par[cur] = r; pdist[cur] = acc; acc ^= d; cur = nxt;
            }
            p = tot; return r;
        };

        while (true) {
            int C = 0;
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                int a = pairs[i].first, b = pairs[i].second;
                if (pair_id_mask & (1U << i)) cls[a] = cls[b] = C++;
                else { cls[a] = C++; cls[b] = C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; sz[v] = 1; }
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    int v = vid(cls[pairs[i].first], cls[pairs[i].second]);
                    sel_v[i] = v; flags[v] |= 2;
                } else sel_v[i] = -1;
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
                    int v1 = vid(ca1, cb1), v2 = vid(ca2, cb2);
                    uint8_t p1, p2;
                    int r1 = find_root(v1, p1), r2 = find_root(v2, p2);
                    if (r1 == r2) {
                        if ((p1 ^ p2) == 0) flags[r1] |= 8; // odd cycle!
                    } else {
                        if (sz[r1] < sz[r2]) { swap(r1, r2); swap(p1, p2); }
                        uint8_t ep = p1 ^ p2 ^ 1;
                        par[r2] = (int16_t)r1; pdist[r2] = ep; sz[r1] += sz[r2];
                        uint8_t f2 = flags[r2];
                        uint8_t nf = (f2 & 9); // bits 0 and 3
                        if (ep == 0) nf |= (f2 & 6);
                        else { if (f2 & 2) nf |= 4; if (f2 & 4) nf |= 2; }
                        flags[r1] |= nf;
                    }
                } else if (a1) {
                    uint8_t p1; flags[find_root(vid(ca1, cb1), p1)] |= 1;
                } else if (a2) {
                    uint8_t p2; flags[find_root(vid(ca2, cb2), p2)] |= 1;
                }
            }

            int newly = 0;
            for (int i = 0; i < P; ++i) {
                if (!(pair_id_mask & (1U << i))) {
                    uint8_t pp; int r = find_root(sel_v[i], pp);
                    uint8_t f = flags[r];
                    if ((f & 1) || (f & 8) || ((f & 6) == 6)) {
                        pair_id_mask |= (1U << i);
                        newly++;
                    }
                }
            }
            if (newly == 0) {
                sc.id_cnt = __builtin_popcount(pair_id_mask);
                sc.total_v = V;
                sc.unforced_v = 0;
                sc.ungrounded_odd_v = 0;
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v) {
                        uint8_t f = flags[v];
                        bool forced = (f & 1) || (f & 8) || ((f & 6) == 6);
                        if (!forced) sc.unforced_v += sz[v];
                        else if (!(f & 1) && (f & 8)) sc.ungrounded_odd_v += sz[v];
                    }
                }
                sc.pass_signed = (sc.id_cnt == P && sc.unforced_v == 0);
                sc.pass_plus = sc.pass_signed ? check_rw3plus_full(pairs) : false;
                return sc;
            }
        }
    }
};

struct SAResult {
    bool found_signed = false;
    bool found_plus = false;
    int best_id = 0;
    int best_unforced_at_max_id = 999999;
    vector<pair<int,int>> best_pairs;
};

SAResult run_sa(const EvalSA &ev, int num_chains, int steps_per_chain, uint64_t seed_base, bool stop_on_signed = true) {
    int F = (int)ev.free_cells.size();
    int P = F / 2;
    SAResult global_best;

    auto energy = [P](const EvalSA::Score &s) -> double {
        // Minimize energy; 0.0 iff pass_signed!
        double e = 0.0;
        e += 5000.0 * s.bad_unary;
        e += 200.0 * (P - s.id_cnt);
        e += 1.0 * s.unforced_v;
        // Slight preference for grounded (RW3+) once pass_signed
        if (s.pass_signed && !s.pass_plus) e += 0.01 * s.ungrounded_odd_v;
        return e;
    };

    mt19937_64 rng(seed_base);
    for (int ch = 0; ch < num_chains; ++ch) {
        // Random initial matching of free_cells, greedily preferring unary_ok and 2 degenerate pairs
        vector<int> perm = ev.free_cells;
        shuffle(perm.begin(), perm.end(), rng);
        vector<pair<int,int>> cur;
        cur.reserve(P);
        // Greedy matching
        vector<uint8_t> used(F, 0);
        // Seed 1 or 2 same-row pairs if possible
        int want_deg = (int)(rng() % 3) + 1;
        for (int i = 0; i < F && want_deg > 0; ++i) {
            if (used[i]) continue;
            for (int j = i + 1; j < F; ++j) {
                if (used[j]) continue;
                if (perm[i] / 4 == perm[j] / 4 && ev.unary_ok[perm[i]][perm[j]]) {
                    used[i] = used[j] = 1;
                    cur.push_back({perm[i], perm[j]});
                    want_deg--;
                    break;
                }
            }
        }
        for (int i = 0; i < F; ++i) {
            if (used[i]) continue;
            int pick = -1;
            for (int j = i + 1; j < F; ++j) {
                if (!used[j] && ev.unary_ok[perm[i]][perm[j]]) { pick = j; break; }
            }
            if (pick == -1) {
                for (int j = i + 1; j < F; ++j) if (!used[j]) { pick = j; break; }
            }
            used[i] = used[pick] = 1;
            cur.push_back({perm[i], perm[pick]});
        }

        auto cur_sc = ev.eval_full(cur);
        double cur_e = energy(cur_sc);

        double T0 = 120.0, T1 = 0.5;
        for (int step = 0; step < steps_per_chain; ++step) {
            if (cur_sc.pass_signed && cur_sc.bad_unary == 0) {
                global_best.found_signed = true;
                if (cur_sc.pass_plus) global_best.found_plus = true;
                global_best.best_id = P;
                global_best.best_unforced_at_max_id = 0;
                global_best.best_pairs = cur;
                if (stop_on_signed && cur_sc.pass_plus) return global_best;
                if (stop_on_signed && !cur_sc.pass_plus && step > steps_per_chain - 5000) return global_best;
            }
            if (cur_sc.bad_unary == 0) {
                if (cur_sc.id_cnt > global_best.best_id ||
                    (cur_sc.id_cnt == global_best.best_id && cur_sc.unforced_v < global_best.best_unforced_at_max_id)) {
                    global_best.best_id = cur_sc.id_cnt;
                    global_best.best_unforced_at_max_id = cur_sc.unforced_v;
                    global_best.best_pairs = cur;
                }
            }

            double frac = (double)step / steps_per_chain;
            double T = T0 * pow(T1 / T0, frac);

            // Propose 2-swap (75%) or 3-swap (25%)
            bool do3 = (rng() % 4 == 0);
            int i = rng() % P;
            int j = rng() % (P - 1); if (j >= i) j++;
            auto old_i = cur[i], old_j = cur[j];
            int k = -1;
            pair<int,int> old_k;

            if (!do3) {
                if (rng() & 1) {
                    cur[i] = {old_i.first, old_j.first};
                    cur[j] = {old_i.second, old_j.second};
                } else {
                    cur[i] = {old_i.first, old_j.second};
                    cur[j] = {old_i.second, old_j.first};
                }
                // Quick reject if creating bad unary when currently 0 bad unary (most of the time)
                if (cur_sc.bad_unary == 0 && (!ev.unary_ok[cur[i].first][cur[i].second] || !ev.unary_ok[cur[j].first][cur[j].second])) {
                    cur[i] = old_i; cur[j] = old_j;
                    continue;
                }
            } else {
                k = rng() % (P - 2);
                if (k >= min(i, j)) k++;
                if (k >= max(i, j)) k++;
                old_k = cur[k];
                int pts[6] = {old_i.first, old_i.second, old_j.first, old_j.second, old_k.first, old_k.second};
                // Random pairing of 6 pts
                for (int t = 5; t > 0; --t) swap(pts[t], pts[rng() % (t + 1)]);
                cur[i] = {pts[0], pts[1]};
                cur[j] = {pts[2], pts[3]};
                cur[k] = {pts[4], pts[5]};
                if (cur_sc.bad_unary == 0 &&
                    (!ev.unary_ok[cur[i].first][cur[i].second] ||
                     !ev.unary_ok[cur[j].first][cur[j].second] ||
                     !ev.unary_ok[cur[k].first][cur[k].second])) {
                    cur[i] = old_i; cur[j] = old_j; cur[k] = old_k;
                    continue;
                }
            }

            auto new_sc = ev.eval_full(cur);
            double new_e = energy(new_sc);
            double de = new_e - cur_e;
            if (de <= 0.0 || uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-de / T)) {
                cur_sc = new_sc;
                cur_e = new_e;
            } else {
                cur[i] = old_i; cur[j] = old_j;
                if (do3) cur[k] = old_k;
            }
        }
    }
    return global_best;
}

int main(int argc, char **argv) {
    int chains = (argc > 1) ? atoi(argv[1]) : 16;
    int steps = (argc > 2) ? atoi(argv[2]) : 40000;

    // Step 0: CALIBRATE SA on 16x4 (0,0,2,8) where N=43 H=0 IS KNOWN TO EXIST!
    {
        cout << "=== Calibrating SA on 16x4 (0,0,2,8) (known solvable, N=43 H=0) ===\n" << flush;
        vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{2},{2},{3},{3},{3},{3},{3},{3},{3},{3}};
        vector<int> sing;
        for (int r = 0; r < 16; ++r) for (int c : rows[r]) sing.push_back(r * 4 + c);
        EvalSA ev; ev.init(16, 4, sing);
        atomic<bool> ok16(false);
        #pragma omp parallel for schedule(dynamic, 1)
        for (int t = 0; t < 16; ++t) {
            if (ok16.load()) continue;
            auto r = run_sa(ev, 2, 25000, 77777ULL + t * 1337ULL, true);
            if (r.found_signed) {
                #pragma omp critical
                {
                    if (!ok16.load()) {
                        ok16.store(true);
                        cout << "  [CALIBRATION SUCCESS!] Thread " << t << " found 16x4 N=43 H=0! RW3+="
                             << r.found_plus << " RW3+-=1\n" << flush;
                    }
                }
            }
        }
        if (!ok16.load()) cout << "  [Calibration did not find 16x4 in 2x25k per thread]\n" << flush;
    }

    // Step 1: Run SA on ALL 15 base types of 14x4 (N=38, H=0) in parallel!
    struct B14 { array<int,4> mult; vector<int> sing; };
    vector<B14> bases;
    for (int a0 = 0; a0 <= 8; ++a0)
      for (int a1 = a0; a1 <= 8 - a0; ++a1)
        for (int a2 = a1; a2 <= 8 - a0 - a1; ++a2) {
            int a3 = 8 - a0 - a1 - a2;
            if (a3 < a2) continue;
            B14 b; b.mult = {a0, a1, a2, a3};
            vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
            for (int c = 0; c < 4; ++c) for (int k = 0; k < b.mult[c]; ++k) rows.push_back({c});
            for (int r = 0; r < 14; ++r) for (int c : rows[r]) b.sing.push_back(r * 4 + c);
            bases.push_back(b);
        }

    cout << "\n=== Running 16-core SA on ALL 15 base types of 14x4 (N=38, H=0), chains="
         << chains << ", steps=" << steps << " ===\n" << flush;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)bases.size(); ++bi) {
        EvalSA ev; ev.init(14, 4, bases[bi].sing);
        auto res = run_sa(ev, chains, steps, 424242ULL + bi * 100003ULL, true);
        #pragma omp critical
        {
            auto &m = bases[bi].mult;
            cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                 << "): best_id=" << res.best_id << "/18, unforced=" << res.best_unforced_at_max_id
                 << " signed=" << res.found_signed << " plus=" << res.found_plus << "\n";
            if (res.found_signed) {
                cout << "  !!! WITNESS 14x4 N=38 H=0 !!!\n  ";
                for (auto [a, b] : res.best_pairs) cout << "(" << a << "," << b << ") ";
                cout << "\n";
            }
            cout << flush;
        }
    }
    return 0;
}
