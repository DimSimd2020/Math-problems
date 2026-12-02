#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

struct EvalTurbo {
    int m, n, MN;
    vector<int> fixed_cells;
    vector<int> free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    uint8_t unary_ok[64][64];
    int cand_id[64][64];
    vector<pair<int,int>> cands;
    int W = 0;
    vector<vector<uint64_t>> compat2; // 1 iff 2-pair passes RW3+-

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
        memset(unary_ok, 0, sizeof(unary_ok));
        memset(cand_id, -1, sizeof(cand_id));
        cands.clear();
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
                if (ok) {
                    int id = (int)cands.size();
                    cands.push_back({a, b});
                    unary_ok[a][b] = unary_ok[b][a] = 1;
                    cand_id[a][b] = cand_id[b][a] = id;
                }
            }
        }
        int C = (int)cands.size();
        W = (C + 63) / 64;
        compat2.assign(C, vector<uint64_t>(W, 0));
        for (int i = 0; i < C; ++i) {
            int a = cands[i].first, b = cands[i].second;
            for (int j = i + 1; j < C; ++j) {
                int c = cands[j].first, d = cands[j].second;
                if (a == c || a == d || b == c || b == d) continue;
                if (check_small_signed({cands[i], cands[j]})) {
                    compat2[i][j >> 6] |= (1ULL << (j & 63));
                    compat2[j][i >> 6] |= (1ULL << (i & 63));
                }
            }
        }
    }

    bool check_small_signed(const vector<pair<int,int>> &pairs) const {
        uint64_t occ = fixed_mask;
        int P = (int)pairs.size();
        for (auto [a, b] : pairs) occ |= (1ULL << a) | (1ULL << b);
        constexpr int MAXV = 2048;
        int16_t par[MAXV]; uint8_t pdist[MAXV], flags[MAXV];
        uint32_t idm = 0;
        int cls[64];
        auto find_root = [&](int x, uint8_t &p) -> int {
            int r = x; uint8_t tot = 0;
            while (par[r] != r) { tot ^= pdist[r]; r = par[r]; }
            int cur = x; uint8_t acc = tot;
            while (par[cur] != r) { int nxt = par[cur]; uint8_t d = pdist[cur]; par[cur] = r; pdist[cur] = acc; acc ^= d; cur = nxt; }
            p = tot; return r;
        };
        while (true) {
            int C = 0; memset(cls, -1, sizeof(cls));
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                int a = pairs[i].first, b = pairs[i].second;
                if (idm & (1U << i)) cls[a] = cls[b] = C++;
                else { cls[a] = C++; cls[b] = C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; }
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) { int v = vid(cls[pairs[i].first], cls[pairs[i].second]); sel_v[i] = v; flags[v] |= 2; }
                else sel_v[i] = -1;
            }
            for (int r = 0; r < m; ++r)
                for (int c1 = 0; c1 < n; ++c1) {
                    int a = r*n+c1; if (!((occ >> a) & 1)) continue;
                    for (int c2 = c1+1; c2 < n; ++c2) {
                        int b = r*n+c2; if (!((occ >> b) & 1)) continue;
                        if (cls[a] != cls[b]) flags[vid(cls[a], cls[b])] |= 1;
                    }
                }
            for (int c = 0; c < n; ++c)
                for (int r1 = 0; r1 < m; ++r1) {
                    int a = r1*n+c; if (!((occ >> a) & 1)) continue;
                    for (int r2 = r1+1; r2 < m; ++r2) {
                        int b = r2*n+c; if (!((occ >> b) & 1)) continue;
                        if (cls[a] != cls[b]) flags[vid(cls[a], cls[b])] |= 1;
                    }
                }
            for (const auto &rc : rects) {
                bool a1 = ((occ>>rc.p)&1) && ((occ>>rc.q)&1) && cls[rc.p]!=cls[rc.q];
                bool a2 = ((occ>>rc.u)&1) && ((occ>>rc.v)&1) && cls[rc.u]!=cls[rc.v];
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
                if (__builtin_popcount(idm) < P) return false;
                for (int v = 0; v < V; ++v) if (par[v] == v && !((flags[v] & 1) || ((flags[v] & 6) == 6))) return false;
                return true;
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
        int bad_pair2;
        uint32_t problem_pair_mask; // bitmask of pairs involved in unforced comps or not identified
        bool pass_signed;
        bool pass_plus;
    };

    Score eval_full(const vector<pair<int,int>> &pairs) const {
        Score sc{};
        int P = (int)pairs.size();
        int cids[32];
        for (int i = 0; i < P; ++i) {
            int c = cand_id[pairs[i].first][pairs[i].second];
            cids[i] = c;
            if (c < 0) sc.bad_unary++;
        }
        for (int i = 0; i < P; ++i) {
            if (cids[i] < 0) continue;
            for (int j = i + 1; j < P; ++j) {
                if (cids[j] < 0) continue;
                if (!((compat2[cids[i]][cids[j] >> 6] >> (cids[j] & 63)) & 1)) {
                    sc.bad_pair2++;
                    sc.problem_pair_mask |= (1U << i) | (1U << j);
                }
            }
        }

        constexpr int MAXV = 2048;
        int16_t par[MAXV]; uint8_t pdist[MAXV], flags[MAXV]; int16_t sz[MAXV];
        uint32_t idm = 0;
        int cls[64];
        int cls_to_pair[64]; // -1 if singleton, else pair index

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
                for (int i = 0; i < P; ++i) if (!(idm & (1U << i))) sc.problem_pair_mask |= (1U << i);
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v) {
                        uint8_t f = flags[v];
                        bool forced = (f & 1) || (f & 8) || ((f & 6) == 6);
                        if (!forced) { sc.unforced_v += sz[v]; sc.unforced_comps++; }
                    }
                }
                if (sc.unforced_v > 0 && sc.unforced_v <= 60) {
                    // Mark pairs involved in unforced vertices for guided moves!
                    int v = 0;
                    for (int x = 0; x < C; ++x) {
                        for (int y = x + 1; y < C; ++y, ++v) {
                            uint8_t pp; int r = find_root(v, pp);
                            uint8_t f = flags[r];
                            if (!((f & 1) || (f & 8) || ((f & 6) == 6))) {
                                if (cls_to_pair[x] >= 0) sc.problem_pair_mask |= (1U << cls_to_pair[x]);
                                if (cls_to_pair[y] >= 0) sc.problem_pair_mask |= (1U << cls_to_pair[y]);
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

struct PTResult {
    bool found_signed = false;
    bool found_plus = false;
    int best_id = 0;
    int best_unforced = 999999;
    vector<pair<int,int>> best_pairs;
};

// Parallel Tempering with R=8 replicas per run!
PTResult run_pt(const EvalTurbo &ev, int total_sweeps, uint64_t seed) {
    int F = (int)ev.free_cells.size();
    int P = F / 2;
    constexpr int R = 8;
    const double temps[R] = {0.35, 0.7, 1.3, 2.5, 4.8, 9.0, 17.0, 32.0};

    auto energy = [P](const EvalTurbo::Score &s) -> double {
        double e = 0.0;
        e += 400.0 * s.bad_unary;
        e += 80.0 * s.bad_pair2;
        e += 12.0 * (P - s.id_cnt);
        e += 1.0 * s.unforced_v + 2.0 * s.unforced_comps;
        return e;
    };

    mt19937_64 rng(seed);
    vector<vector<pair<int,int>>> states(R);
    vector<EvalTurbo::Score> scores(R);
    vector<double> energies(R);

    for (int r = 0; r < R; ++r) {
        vector<int> perm = ev.free_cells;
        shuffle(perm.begin(), perm.end(), rng);
        vector<uint8_t> used(F, 0);
        int want_deg = (int)(rng() % 3) + 1;
        for (int i = 0; i < F && want_deg > 0; ++i) {
            if (used[i]) continue;
            for (int j = i + 1; j < F; ++j) {
                if (!used[j] && perm[i]/4 == perm[j]/4 && ev.unary_ok[perm[i]][perm[j]]) {
                    used[i] = used[j] = 1; states[r].push_back({perm[i], perm[j]}); want_deg--; break;
                }
            }
        }
        for (int i = 0; i < F; ++i) {
            if (used[i]) continue;
            int pick = -1;
            for (int j = i + 1; j < F; ++j) if (!used[j] && ev.unary_ok[perm[i]][perm[j]]) { pick = j; break; }
            if (pick == -1) for (int j = i + 1; j < F; ++j) if (!used[j]) { pick = j; break; }
            used[i] = used[pick] = 1; states[r].push_back({perm[i], perm[pick]});
        }
        scores[r] = ev.eval_full(states[r]);
        energies[r] = energy(scores[r]);
    }

    PTResult best;
    uniform_real_distribution<double> U(0.0, 1.0);

    for (int sweep = 0; sweep < total_sweeps; ++sweep) {
        for (int r = 0; r < R; ++r) {
            auto &cur = states[r];
            auto &cur_sc = scores[r];
            double &cur_e = energies[r];

            // Pick i: 50% guided from problem_pair_mask if nonzero!
            int i;
            if (cur_sc.problem_pair_mask && (rng() & 1)) {
                int cnt = __builtin_popcount(cur_sc.problem_pair_mask);
                int pick = rng() % cnt;
                uint32_t msk = cur_sc.problem_pair_mask;
                while (pick--) msk &= msk - 1;
                i = __builtin_ctz(msk);
            } else {
                i = rng() % P;
            }
            int j = rng() % (P - 1); if (j >= i) j++;
            bool do3 = (rng() % 4 == 0);
            auto old_i = cur[i], old_j = cur[j];
            int k = -1; pair<int,int> old_k;

            if (!do3) {
                if (rng() & 1) { cur[i] = {old_i.first, old_j.first}; cur[j] = {old_i.second, old_j.second}; }
                else { cur[i] = {old_i.first, old_j.second}; cur[j] = {old_i.second, old_j.first}; }
            } else {
                k = rng() % (P - 2);
                if (k >= min(i, j)) k++;
                if (k >= max(i, j)) k++;
                old_k = cur[k];
                int pts[6] = {old_i.first, old_i.second, old_j.first, old_j.second, old_k.first, old_k.second};
                for (int t = 5; t > 0; --t) swap(pts[t], pts[rng() % (t + 1)]);
                cur[i] = {pts[0], pts[1]}; cur[j] = {pts[2], pts[3]}; cur[k] = {pts[4], pts[5]};
            }

            // Fast unary rejection on cold replicas
            if (r < 4 && cur_sc.bad_unary == 0) {
                bool bad = !ev.unary_ok[cur[i].first][cur[i].second] || !ev.unary_ok[cur[j].first][cur[j].second]
                         || (do3 && !ev.unary_ok[cur[k].first][cur[k].second]);
                if (bad) { cur[i] = old_i; cur[j] = old_j; if (do3) cur[k] = old_k; continue; }
            }

            auto new_sc = ev.eval_full(cur);
            double new_e = energy(new_sc);
            double de = new_e - cur_e;
            if (de <= 0.0 || U(rng) < exp(-de / temps[r])) {
                cur_sc = new_sc; cur_e = new_e;
                if (cur_sc.bad_unary == 0 && cur_sc.bad_pair2 == 0) {
                    if (cur_sc.id_cnt > best.best_id ||
                        (cur_sc.id_cnt == best.best_id && cur_sc.unforced_v < best.best_unforced)) {
                        best.best_id = cur_sc.id_cnt;
                        best.best_unforced = cur_sc.unforced_v;
                        best.best_pairs = cur;
                    }
                    if (cur_sc.pass_signed) {
                        best.found_signed = true;
                        best.found_plus = cur_sc.pass_plus;
                        best.best_pairs = cur;
                        return best;
                    }
                }
            } else {
                cur[i] = old_i; cur[j] = old_j; if (do3) cur[k] = old_k;
            }
        }
        // Replica exchange every 5 sweeps
        if ((sweep % 5) == 0) {
            int offset = (sweep / 5) & 1;
            for (int r = offset; r + 1 < R; r += 2) {
                double beta_diff = (1.0 / temps[r]) - (1.0 / temps[r + 1]);
                double delta = beta_diff * (energies[r] - energies[r + 1]);
                if (delta >= 0.0 || U(rng) < exp(delta)) {
                    swap(states[r], states[r + 1]);
                    swap(scores[r], scores[r + 1]);
                    swap(energies[r], energies[r + 1]);
                }
            }
        }
    }
    return best;
}

int main(int argc, char **argv) {
    int sweeps = (argc > 1) ? atoi(argv[1]) : 40000;

    // Step 0: Calibrate Parallel Tempering on 16x4 (0,0,2,8) (known N=43 H=0)!
    {
        cout << "=== Calibrating Parallel Tempering on 16x4 (0,0,2,8) ===\n" << flush;
        vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3},{2},{2},{3},{3},{3},{3},{3},{3},{3},{3}};
        vector<int> sing; for (int r = 0; r < 16; ++r) for (int c : rows[r]) sing.push_back(r*4+c);
        EvalTurbo ev; ev.init(16, 4, sing);
        atomic<bool> ok16(false);
        #pragma omp parallel for schedule(dynamic, 1)
        for (int t = 0; t < 16; ++t) {
            if (ok16.load()) continue;
            auto res = run_pt(ev, 20000, 99991ULL + t * 2027ULL);
            #pragma omp critical
            {
                if (res.found_signed && !ok16.load()) {
                    ok16.store(true);
                    cout << "  [16x4 CALIBRATION SOLVED!] Thread " << t << " RW3+=" << res.found_plus << " RW3+-=1\n" << flush;
                } else if (!ok16.load() && t < 3) {
                    cout << "  [16x4 thread " << t << ": id=" << res.best_id << "/21 unforced=" << res.best_unforced << "]\n" << flush;
                }
            }
        }
        if (!ok16.load()) cout << "  [16x4 calibration best checked above]\n" << flush;
    }

    // Step 1: Run Parallel Tempering on ALL 15 base types of 14x4 (N=38, H=0)!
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

    cout << "\n=== Running 16-core Parallel Tempering on ALL 15 base types of 14x4 (sweeps=" << sweeps << ") ===\n" << flush;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int bi = 0; bi < (int)bases.size(); ++bi) {
        EvalTurbo ev; ev.init(14, 4, bases[bi].sing);
        auto res = run_pt(ev, sweeps, 131313ULL + bi * 1000003ULL);
        #pragma omp critical
        {
            auto &m = bases[bi].mult;
            cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                 << "): best_id=" << res.best_id << "/18, unforced=" << res.best_unforced
                 << " signed=" << res.found_signed << " plus=" << res.found_plus << "\n";
            if (res.found_signed) {
                cout << "  !!! WITNESS 14x4 N=38 H=0 FOUND !!!\n  ";
                for (auto [a, b] : res.best_pairs) cout << "(" << a << "," << b << ") ";
                cout << "\n";
            }
            cout << flush;
        }
    }
    return 0;
}
