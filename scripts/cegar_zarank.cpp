#include <bits/stdc++.h>
#include <omp.h>
#include "cadical.hpp"

using namespace std;

// Exact RW3+- and RW3+ evaluator + MUS core extractor + CaDiCaL IPASIR-UP CEGAR solver
struct Board {
    int m, n, MN;
    vector<int> fixed_cells;
    vector<int> free_cells;
    uint64_t fixed_mask = 0;
    struct Rect { uint8_t p, q, u, v; };
    vector<Rect> rects;
    vector<pair<int,int>> cands; // 0-indexed, SAT var = idx + 1
    int cand_id[64][64];
    vector<vector<int>> cell_cands; // cands incident to cell a
    vector<int> degen_cands;
    vector<pair<int,int>> comp_pairs; // pairs of cand indices (i < j) that are complementary
    vector<array<int,4>> sym_col_perms; // not needed yet; identical singleton row groups:
    vector<vector<int>> sing_row_groups; // groups of identical singleton rows for symmetry breaking

    void init(int M, int N, const vector<vector<int>> &row_fixed) {
        m = M; n = N; MN = M * N;
        fixed_cells.clear();
        fixed_mask = 0;
        for (int r = 0; r < m; ++r) {
            for (int c : row_fixed[r]) {
                int a = r * n + c;
                fixed_cells.push_back(a);
                fixed_mask |= (1ULL << a);
            }
        }
        free_cells.clear();
        for (int a = 0; a < MN; ++a)
            if (!((fixed_mask >> a) & 1)) free_cells.push_back(a);

        // Identify identical singleton row groups (degree 1 rows with same fixed col)
        sing_row_groups.clear();
        map<vector<int>, vector<int>> row_sig;
        for (int r = 0; r < m; ++r) {
            vector<int> s = row_fixed[r];
            sort(s.begin(), s.end());
            row_sig[s].push_back(r);
        }
        for (auto &[sig, rs] : row_sig) {
            if (rs.size() >= 2) sing_row_groups.push_back(rs);
        }

        rects.clear();
        for (int r1 = 0; r1 < m; ++r1)
            for (int r2 = r1 + 1; r2 < m; ++r2)
                for (int c1 = 0; c1 < n; ++c1)
                    for (int c2 = c1 + 1; c2 < n; ++c2)
                        rects.push_back({
                            (uint8_t)(r1*n+c1), (uint8_t)(r2*n+c2),
                            (uint8_t)(r1*n+c2), (uint8_t)(r2*n+c1)
                        });

        memset(cand_id, -1, sizeof(cand_id));
        cands.clear();
        cell_cands.assign(MN, {});
        for (size_t i = 0; i < free_cells.size(); ++i) {
            for (size_t j = i + 1; j < free_cells.size(); ++j) {
                int a = free_cells[i], b = free_cells[j];
                if (unary_ok(a, b)) {
                    int id = (int)cands.size();
                    cands.push_back({a, b});
                    cand_id[a][b] = cand_id[b][a] = id;
                    cell_cands[a].push_back(id);
                    cell_cands[b].push_back(id);
                }
            }
        }
        degen_cands.clear();
        comp_pairs.clear();
        for (int i = 0; i < (int)cands.size(); ++i) {
            auto [a, b] = cands[i];
            int r = a / n, c = a % n, s = b / n, d = b % n;
            if (r == s || c == d) {
                degen_cands.push_back(i);
            } else {
                int u = r * n + d, v = s * n + c;
                int j = cand_id[u][v];
                if (j > i) comp_pairs.push_back({i, j});
            }
        }
    }

    bool unary_ok(int a, int b) const {
        int r = a / n, c = a % n, s = b / n, d = b % n;
        if (r != s && c != d) {
            int u = r * n + d, v = s * n + c;
            if (((fixed_mask >> u) & 1) && ((fixed_mask >> v) & 1)) return false;
        }
        for (int t = 0; t < m; ++t) {
            if (t == r || t == s) continue;
            if (!((fixed_mask >> (t*n + c)) & 1)) continue;
            if (!((fixed_mask >> (t*n + d)) & 1)) continue;
            for (int e = 0; e < n; ++e) {
                if (e == c || e == d) continue;
                if (((fixed_mask >> (t*n + e)) & 1) &&
                    ((fixed_mask >> (r*n + e)) & 1) &&
                    ((fixed_mask >> (s*n + e)) & 1)) return false;
            }
        }
        return true;
    }

    // Exact RW3+- check (on partial or full subset of pairs; unused cells are holes).
    // Returns true iff RW3+- accepts.
    bool check_rw3pm(const vector<int> &pair_ids) const {
        uint64_t occ = fixed_mask;
        int P = (int)pair_ids.size();
        int pa[32], pb[32];
        for (int i = 0; i < P; ++i) {
            pa[i] = cands[pair_ids[i]].first;
            pb[i] = cands[pair_ids[i]].second;
            occ |= (1ULL << pa[i]) | (1ULL << pb[i]);
        }

        constexpr int MAXV = 2048; // up to 64 classes -> 2016 vertices
        int16_t par[MAXV];
        uint8_t pdist[MAXV];
        uint8_t flags[MAXV]; // bit0: zero-ground/odd-cycle, bit1: sel even, bit2: sel odd
        uint32_t idm = 0;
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

        // Pre-collect occupied cells per row and col
        int r_cells[24][8], r_cnt[24];
        int c_cells[8][24], c_cnt[8];
        for (int r = 0; r < m; ++r) r_cnt[r] = 0;
        for (int c = 0; c < n; ++c) c_cnt[c] = 0;
        uint64_t tmp = occ;
        while (tmp) {
            int a = __builtin_ctzll(tmp);
            tmp &= tmp - 1;
            int r = a / n, c = a % n;
            r_cells[r][r_cnt[r]++] = a;
            c_cells[c][c_cnt[c]++] = a;
        }

        while (true) {
            int C = 0;
            for (int a : fixed_cells) cls[a] = C++;
            for (int i = 0; i < P; ++i) {
                if (idm & (1U << i)) cls[pa[i]] = cls[pb[i]] = C++;
                else { cls[pa[i]] = C++; cls[pb[i]] = C++; }
            }
            int V = C * (C - 1) / 2;
            auto vid = [C](int x, int y) -> int {
                if (x > y) swap(x, y);
                return x * (2 * C - x - 1) / 2 + (y - x - 1);
            };
            for (int v = 0; v < V; ++v) { par[v] = (int16_t)v; pdist[v] = 0; flags[v] = 0; }
            int sel_v[32];
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) {
                    int v = vid(cls[pa[i]], cls[pb[i]]);
                    sel_v[i] = v;
                    flags[v] |= 2;
                } else sel_v[i] = -1;
            }
            for (int r = 0; r < m; ++r) {
                int cnt = r_cnt[r];
                for (int i = 0; i < cnt; ++i) {
                    int ca = cls[r_cells[r][i]];
                    for (int j = i + 1; j < cnt; ++j) {
                        int cb = cls[r_cells[r][j]];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (int c = 0; c < n; ++c) {
                int cnt = c_cnt[c];
                for (int i = 0; i < cnt; ++i) {
                    int ca = cls[c_cells[c][i]];
                    for (int j = i + 1; j < cnt; ++j) {
                        int cb = cls[c_cells[c][j]];
                        if (ca != cb) flags[vid(ca, cb)] |= 1;
                    }
                }
            }
            for (const auto &rc : rects) {
                bool o1 = ((occ >> rc.p) & 1) && ((occ >> rc.q) & 1);
                bool o2 = ((occ >> rc.u) & 1) && ((occ >> rc.v) & 1);
                bool a1 = o1 && (cls[rc.p] != cls[rc.q]);
                bool a2 = o2 && (cls[rc.u] != cls[rc.v]);
                if (a1 && a2) {
                    uint8_t p1, p2;
                    int r1 = find_root(vid(cls[rc.p], cls[rc.q]), p1);
                    int r2 = find_root(vid(cls[rc.u], cls[rc.v]), p2);
                    if (r1 == r2) {
                        if ((p1 ^ p2) == 0) flags[r1] |= 1;
                    } else {
                        uint8_t ep = p1 ^ p2 ^ 1;
                        par[r2] = (int16_t)r1;
                        pdist[r2] = ep;
                        uint8_t f2 = flags[r2], nf = f2 & 1;
                        if (ep == 0) nf |= (f2 & 6);
                        else { if (f2 & 2) nf |= 4; if (f2 & 4) nf |= 2; }
                        flags[r1] |= nf;
                    }
                } else if (a1) {
                    uint8_t p1;
                    flags[find_root(vid(cls[rc.p], cls[rc.q]), p1)] |= 1;
                } else if (a2) {
                    uint8_t p2;
                    flags[find_root(vid(cls[rc.u], cls[rc.v]), p2)] |= 1;
                }
            }
            int newly = 0;
            for (int i = 0; i < P; ++i) {
                if (!(idm & (1U << i))) {
                    uint8_t pp; int r = find_root(sel_v[i], pp);
                    if ((flags[r] & 1) || ((flags[r] & 6) == 6)) {
                        idm |= (1U << i);
                        newly++;
                    }
                }
            }
            if (newly == 0) {
                if (__builtin_popcount(idm) < P) return false;
                for (int v = 0; v < V; ++v) {
                    if (par[v] == v && !((flags[v] & 1) || ((flags[v] & 6) == 6))) return false;
                }
                return true;
            }
        }
    }

    // Exact RW3+ check (no odd cycles, no opposite-parity selected pairs except complementary-pair rule)
    bool check_rw3plus(const vector<int> &pair_ids) const {
        uint64_t occ = fixed_mask;
        int P = (int)pair_ids.size();
        int partner[64], pair_of[64];
        memset(partner, -1, sizeof(partner));
        memset(pair_of, -1, sizeof(pair_of));
        for (int i = 0; i < P; ++i) {
            int a = cands[pair_ids[i]].first, b = cands[pair_ids[i]].second;
            occ |= (1ULL << a) | (1ULL << b);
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
            int a = cands[pair_ids[pid]].first, b = cands[pair_ids[pid]].second;
            int ra = rep[a], rb = rep[b]; if (ra > rb) swap(ra, rb);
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
            for (int c1 = 0; c1 < n; ++c1) {
                int a = r*n+c1; if (!((occ >> a) & 1)) continue;
                for (int c2 = c1 + 1; c2 < n; ++c2) {
                    int b = r*n+c2; if (!((occ >> b) & 1)) continue;
                    if (partner[a] == b) merge_p(pair_of[a]); else add_o(a, b);
                }
            }
        for (int c = 0; c < n; ++c)
            for (int r1 = 0; r1 < m; ++r1) {
                int a = r1*n+c; if (!((occ >> a) & 1)) continue;
                for (int r2 = r1 + 1; r2 < m; ++r2) {
                    int b = r2*n+c; if (!((occ >> b) & 1)) continue;
                    if (partner[a] == b) merge_p(pair_of[a]); else add_o(a, b);
                }
            }
        for (const auto &rc : rects) {
            bool o1 = ((occ >> rc.p) & 1) && ((occ >> rc.q) & 1);
            bool o2 = ((occ >> rc.u) & 1) && ((occ >> rc.v) & 1);
            if (o1 && o2 && partner[rc.p] == rc.q && partner[rc.u] == rc.v) {
                merge_p(pair_of[rc.p]); merge_p(pair_of[rc.u]);
            }
        }
        bool ch = true;
        while (ch) {
            ch = false;
            for (const auto &rc : rects) {
                int p = rc.p, q = rc.q, u = rc.u, v = rc.v;
                bool o1 = ((occ >> p) & 1) && ((occ >> q) & 1);
                bool o2 = ((occ >> u) & 1) && ((occ >> v) & 1);
                if (!o1 && !o2) continue;
                if (!o1) {
                    if (partner[u] == v) { if (merge_p(pair_of[u])) ch = true; }
                    else { if (add_o(u, v)) ch = true; }
                    continue;
                }
                if (!o2) {
                    if (partner[p] == q) { if (merge_p(pair_of[p])) ch = true; }
                    else { if (add_o(p, q)) ch = true; }
                    continue;
                }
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
        for (int a = 0; a < MN; ++a) if (((occ >> a) & 1) && rep[a] == a) rmask |= (1ULL << a);
        uint64_t tmp = rmask;
        while (tmp) {
            int a = __builtin_ctzll(tmp); tmp &= tmp - 1;
            if ((orth[a] & rmask) != (rmask ^ (1ULL << a))) return false;
        }
        return true;
    }

    // Extract minimal failing subset (MUS) of a failing pair list
    vector<int> extract_mus(const vector<int> &failing, bool use_plus) const {
        vector<int> cur = failing;
        // Try deleting pairs from oldest to newest (often keeps the newest triggering pair!)
        for (int i = 0; i < (int)cur.size(); ) {
            vector<int> trial;
            trial.reserve(cur.size() - 1);
            for (int j = 0; j < (int)cur.size(); ++j) if (j != i) trial.push_back(cur[j]);
            bool ok = use_plus ? check_rw3plus(trial) : check_rw3pm(trial);
            if (!ok) {
                cur.swap(trial);
            } else {
                ++i;
            }
        }
        return cur;
    }
};

struct ZarankProp : public CaDiCaL::ExternalPropagator {
    const Board &B;
    bool use_plus;
    int num_cands;
    vector<int> trail; // positive cand indices assigned true
    vector<size_t> level_sizes;
    deque<vector<int>> pending_clauses;
    int lit_idx = 0;
    bool dirty = false;

    uint64_t partial_checks = 0;
    uint64_t partial_cuts = 0;
    uint64_t model_checks = 0;
    uint64_t model_cuts = 0;
    uint64_t total_cut_len = 0;
    int min_cut = 999, max_cut = 0;
    int check_every_k = 1; // check partial every assignment when |trail| >= 3
    int min_partial_check = 3;

    ZarankProp(const Board &b, bool plus_mode) : B(b), use_plus(plus_mode), num_cands((int)b.cands.size()) {
        is_lazy = false;
        are_reasons_forgettable = false;
    }

    void notify_assignment(const vector<int> &lits) override {
        for (int lit : lits) {
            if (lit > 0 && lit <= num_cands) {
                trail.push_back(lit - 1);
                dirty = true;
            }
        }
    }

    void notify_new_decision_level() override {
        level_sizes.push_back(trail.size());
    }

    void notify_backtrack(size_t new_level) override {
        if (new_level < level_sizes.size()) {
            trail.resize(level_sizes[new_level]);
            level_sizes.resize(new_level);
        }
        dirty = false;
    }

    bool check_and_queue_cut(const vector<int> &pairs, bool is_model) {
        bool ok = use_plus ? B.check_rw3plus(pairs) : B.check_rw3pm(pairs);
        if (ok) return true;
        vector<int> mus = B.extract_mus(pairs, use_plus);
        vector<int> cl;
        cl.reserve(mus.size());
        for (int cid : mus) cl.push_back(-(cid + 1));
        pending_clauses.push_back(move(cl));
        if (is_model) model_cuts++; else partial_cuts++;
        int sz = (int)mus.size();
        total_cut_len += sz;
        if (sz < min_cut) min_cut = sz;
        if (sz > max_cut) max_cut = sz;
        return false;
    }

    bool cb_has_external_clause(bool &is_forgettable) override {
        if (pending_clauses.empty() && dirty && (int)trail.size() >= min_partial_check) {
            dirty = false;
            partial_checks++;
            check_and_queue_cut(trail, false);
        }
        if (pending_clauses.empty()) return false;
        // Short clauses (<=6) are irredundant; longer ones can be forgettable so DB stays lean
        is_forgettable = (pending_clauses.front().size() > 7);
        lit_idx = 0;
        return true;
    }

    int cb_add_external_clause_lit() override {
        auto &cl = pending_clauses.front();
        if (lit_idx < (int)cl.size()) return cl[lit_idx++];
        pending_clauses.pop_front();
        lit_idx = 0;
        return 0;
    }

    bool cb_check_found_model(const vector<int> &model) override {
        vector<int> pairs;
        for (int lit : model) {
            if (lit > 0 && lit <= num_cands) pairs.push_back(lit - 1);
        }
        model_checks++;
        return check_and_queue_cut(pairs, true);
    }
};

struct SolveOutcome {
    int status; // 10=SAT, 20=UNSAT, 0=TIMEOUT
    vector<pair<int,int>> witness;
    bool witness_rw3plus = false;
    bool witness_rw3pm = false;
    double elapsed_sec = 0;
    uint64_t partial_cuts = 0, model_cuts = 0, partial_checks = 0, model_checks = 0;
    double avg_cut = 0;
};

SolveOutcome solve_board(const Board &B, bool use_plus, bool sym_break, double time_limit_sec, int seed = 1) {
    auto t0 = chrono::steady_clock::now();
    CaDiCaL::Solver solver;
    solver.set("seed", seed);
    solver.set("quiet", 1);

    ZarankProp prop(B, use_plus);
    solver.connect_external_propagator(&prop);

    int C = (int)B.cands.size();
    for (int i = 1; i <= C; ++i) solver.add_observed_var(i);

    // 1. Exactly-one pair per free cell
    for (int a : B.free_cells) {
        const auto &inc = B.cell_cands[a];
        // ALO
        for (int id : inc) solver.add(id + 1);
        solver.add(0);
        // AMO (pairwise)
        for (size_t i = 0; i < inc.size(); ++i)
            for (size_t j = i + 1; j < inc.size(); ++j)
                solver.clause(-(inc[i] + 1), -(inc[j] + 1));
    }

    // 2. All 2-pair cuts (fast precomputation)
    int cuts2 = 0;
    for (int i = 0; i < C; ++i) {
        auto [a, b] = B.cands[i];
        for (int j = i + 1; j < C; ++j) {
            auto [c, d] = B.cands[j];
            if (a == c || a == d || b == c || b == d) continue;
            bool ok = use_plus ? B.check_rw3plus({i, j}) : B.check_rw3pm({i, j});
            if (!ok) {
                solver.clause(-(i + 1), -(j + 1));
                cuts2++;
            }
        }
    }

    // 3. Bootstrap clause: at least one degenerate OR complementary pair (100% sound for H=0!)
    int next_var = C + 1;
    vector<int> boot;
    for (int id : B.degen_cands) boot.push_back(id + 1);
    for (auto [i, j] : B.comp_pairs) {
        int y = next_var++;
        // y -> x_i AND y -> x_j  (so boot can only be satisfied via y if both x_i and x_j are true)
        solver.clause(-y, i + 1);
        solver.clause(-y, j + 1);
        boot.push_back(y);
    }
    for (int lit : boot) solver.add(lit);
    solver.add(0);

    // 4. Optional SOUND symmetry breaking on identical singleton rows:
    // If rows r0 < r1 < ... < r_{k-1} have identical fixed col c_fix,
    // pick the first free col c0 != c_fix. Define partner_key(r) = partner cell of (r, c0).
    // Wait: swapping row r_a and r_b swaps their partner cells (and maps r_a <-> r_b inside partners!).
    // Careful! Simple invariant: sort rows by their minimum partner cell index? Wait: swapping r_a and r_b
    // changes cell indices in rows r_a and r_b!
    // SAFE invariant: sort identical singleton rows r_0 < r_1 < ... by whether they contain a row-degenerate pair,
    // OR even cleaner & 100% sound: lex order of partners in a FIXED non-singleton row/col? No, swapping r_a, r_b
    // only changes indices inside rows r_a, r_b! Wait: let's prove what is 100% sound for swapping adjacent identical rows r1 < r2:
    // Let c0 be the smallest free column of {r1, r2}. Let p1 = partner(r1, c0), p2 = partner(r2, c0).
    // Case 1: p1 and p2 are BOTH outside rows {r1, r2}. Swapping r1 <-> r2 swaps p1 <-> p2 without changing either index!
    //         So we can require p1 <= p2 (i.e. forbid p1 > p2 whenever both p1, p2 are outside {r1, r2})!
    // WAIT: what if there are k identical rows R = {r_0, ..., r_{k-1}}?
    // Any permutation of R permutes the values f(r) = partner(r, c0) for all r whose partner is OUTSIDE R,
    // AND maps "partner inside R" to "partner inside R"!
    // So if we define key(r) = partner(r, c0) if partner(r, c0) is OUTSIDE R, else -1 (Wait: or +999):
    // Wait: if we sort R by key(r) with tie-breaking, ANY matching has a permutation of R such that
    // for all t = 0..k-2: key(r_t) <= key(r_{t+1})!
    // CHECK THAT! Does permuting R preserve the set of rows whose partner(r, c0) is outside R, AND preserve the exact cell index of every partner outside R?!
    // YES!! Because any cell OUTSIDE R is FIXED by every permutation of R!!
    // So for each r in R, its partner in (r, c0) is either OUTSIDE R (a fixed integer in [0..MN-1]) or INSIDE R (mark as key = MN).
    // Under ANY permutation pi of R:
    //   key(pi(r)) = key(r)!!
    // THEREFORE sorting R so key(r_0) <= key(r_1) <= ... <= key(r_{k-1}) is 100% EXACTLY SOUND (zero loss of generality)!!
    if (sym_break) {
        for (const auto &grp : B.sing_row_groups) {
            // Find first free column of grp[0]
            int r0 = grp[0];
            int c0 = -1;
            for (int c = 0; c < B.n; ++c) {
                if (!((B.fixed_mask >> (r0 * B.n + c)) & 1)) { c0 = c; break; }
            }
            if (c0 < 0) continue;
            uint64_t grp_mask = 0;
            for (int r : grp)
                for (int c = 0; c < B.n; ++c)
                    grp_mask |= (1ULL << (r * B.n + c));

            auto get_key = [&](int cell_in_r, int cand_idx) -> int {
                auto [a, b] = B.cands[cand_idx];
                int other = (a == cell_in_r) ? b : a;
                if ((grp_mask >> other) & 1) return B.MN; // inside group
                return other; // outside group: invariant under permuting grp!
            };
            for (size_t gi = 0; gi + 1 < grp.size(); ++gi) {
                int cell1 = grp[gi] * B.n + c0;
                int cell2 = grp[gi + 1] * B.n + c0;
                for (int id1 : B.cell_cands[cell1]) {
                    int k1 = get_key(cell1, id1);
                    for (int id2 : B.cell_cands[cell2]) {
                        if (id1 == id2) continue;
                        int k2 = get_key(cell2, id2);
                        if (k1 > k2) {
                            solver.clause(-(id1 + 1), -(id2 + 1));
                        }
                    }
                }
            }
        }
    }

    struct TimerTerm : public CaDiCaL::Terminator {
        chrono::steady_clock::time_point deadline;
        bool has_limit;
        bool terminate() override {
            if (!has_limit) return false;
            return chrono::steady_clock::now() >= deadline;
        }
    } term;
    term.has_limit = (time_limit_sec > 0);
    term.deadline = t0 + chrono::milliseconds((int64_t)(time_limit_sec * 1000.0));
    solver.connect_terminator(&term);

    int res = solver.solve();
    double elapsed = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    SolveOutcome out;
    out.status = res;
    out.elapsed_sec = elapsed;
    out.partial_cuts = prop.partial_cuts;
    out.model_cuts = prop.model_cuts;
    out.partial_checks = prop.partial_checks;
    out.model_checks = prop.model_checks;
    uint64_t tc = prop.partial_cuts + prop.model_cuts;
    out.avg_cut = tc ? (double)prop.total_cut_len / tc : 0.0;

    if (res == 10) {
        vector<int> pids;
        for (int i = 0; i < C; ++i) {
            if (solver.val(i + 1) > 0) {
                pids.push_back(i);
                out.witness.push_back(B.cands[i]);
            }
        }
        out.witness_rw3pm = B.check_rw3pm(pids);
        out.witness_rw3plus = B.check_rw3plus(pids);
    }

    solver.disconnect_terminator();
    solver.disconnect_external_propagator();
    return out;
}

vector<vector<int>> make_4col_rows(const array<int,4> &mult) {
    vector<vector<int>> rows = {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    for (int c = 0; c < 4; ++c)
        for (int k = 0; k < mult[c]; ++k) rows.push_back({c});
    return rows;
}

int main(int argc, char **argv) {
    string mode = (argc > 1) ? argv[1] : "cal";
    double tlim = (argc > 2) ? atof(argv[2]) : 30.0;
    bool use_plus = (argc > 3 && string(argv[3]) == "plus");

    if (mode == "cal") {
        // 1. Calibration on 10x4 (0,0,0,4) -> UNSAT (z_SL(10,4)=27 < 28)
        {
            Board B; B.init(10, 4, make_4col_rows({0,0,0,4}));
            auto o = solve_board(B, use_plus, true, tlim);
            cout << "[CAL 10x4 (0,0,0,4) UNSAT expected] status=" << o.status
                 << " t=" << fixed << setprecision(3) << o.elapsed_sec << "s"
                 << " pcuts=" << o.partial_cuts << " mcuts=" << o.model_cuts
                 << " avg_core=" << setprecision(2) << o.avg_cut << "\n" << flush;
        }
        // 2. Calibration on 12x4 (0,0,0,6) -> UNSAT (z_SL(12,4)=32 < 33)
        {
            Board B; B.init(12, 4, make_4col_rows({0,0,0,6}));
            auto o = solve_board(B, use_plus, true, tlim);
            cout << "[CAL 12x4 (0,0,0,6) UNSAT expected] status=" << o.status
                 << " t=" << fixed << setprecision(3) << o.elapsed_sec << "s"
                 << " pcuts=" << o.partial_cuts << " mcuts=" << o.model_cuts
                 << " avg_core=" << setprecision(2) << o.avg_cut << "\n" << flush;
        }
        // 3. Calibration on 16x4 (0,0,2,8) -> SAT (z_RL(16,4)=43, H=0)
        {
            Board B; B.init(16, 4, make_4col_rows({0,0,2,8}));
            auto o = solve_board(B, use_plus, true, tlim);
            cout << "[CAL 16x4 (0,0,2,8) SAT expected]   status=" << o.status
                 << " t=" << fixed << setprecision(3) << o.elapsed_sec << "s"
                 << " pcuts=" << o.partial_cuts << " mcuts=" << o.model_cuts
                 << " avg_core=" << setprecision(2) << o.avg_cut
                 << " rw3+-=" << o.witness_rw3pm << " rw3+=" << o.witness_rw3plus << "\n" << flush;
        }
        return 0;
    }

    if (mode == "solve14") {
        vector<array<int,4>> mults;
        for (int a0 = 0; a0 <= 8; ++a0)
          for (int a1 = a0; a1 <= 8 - a0; ++a1)
            for (int a2 = a1; a2 <= 8 - a0 - a1; ++a2) {
                int a3 = 8 - a0 - a1 - a2;
                if (a3 < a2) continue;
                mults.push_back({a0, a1, a2, a3});
            }
        cout << "=== CEGAR IPASIR-UP on ALL " << mults.size() << " bases of 14x4 (N=38, H=0), mode="
             << (use_plus ? "RW3+" : "RW3+-") << ", tlim=" << tlim << "s ===\n" << flush;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int bi = 0; bi < (int)mults.size(); ++bi) {
            Board B; B.init(14, 4, make_4col_rows(mults[bi]));
            auto o = solve_board(B, use_plus, true, tlim, 100 + bi);
            #pragma omp critical
            {
                auto m = mults[bi];
                cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                     << ") cands=" << B.cands.size()
                     << " -> status=" << (o.status==10 ? "SAT!!" : o.status==20 ? "UNSAT" : "TIMEOUT")
                     << " t=" << fixed << setprecision(2) << o.elapsed_sec << "s"
                     << " pcuts=" << o.partial_cuts << " mcuts=" << o.model_cuts
                     << " avg_core=" << setprecision(2) << o.avg_cut << "\n";
                if (o.status == 10) {
                    cout << "  !!! WITNESS 14x4 N=38 H=0 FOUND (RW3+-=" << o.witness_rw3pm
                         << ", RW3+=" << o.witness_rw3plus << ") !!!\n  ";
                    for (auto [a, b] : o.witness) cout << "(" << a << "," << b << ") ";
                    cout << "\n";
                }
                cout << flush;
            }
        }
        return 0;
    }

    if (mode == "solve12") {
        vector<array<int,4>> mults;
        for (int a0 = 0; a0 <= 6; ++a0)
          for (int a1 = a0; a1 <= 6 - a0; ++a1)
            for (int a2 = a1; a2 <= 6 - a0 - a1; ++a2) {
                int a3 = 6 - a0 - a1 - a2;
                if (a3 < a2) continue;
                mults.push_back({a0, a1, a2, a3});
            }
        cout << "=== CEGAR IPASIR-UP on ALL " << mults.size() << " bases of 12x4 (N=33, H=0), mode="
             << (use_plus ? "RW3+" : "RW3+-") << ", tlim=" << tlim << "s ===\n" << flush;
        #pragma omp parallel for schedule(dynamic, 1)
        for (int bi = 0; bi < (int)mults.size(); ++bi) {
            Board B; B.init(12, 4, make_4col_rows(mults[bi]));
            auto o = solve_board(B, use_plus, true, tlim, 100 + bi);
            #pragma omp critical
            {
                auto m = mults[bi];
                cout << "Base #" << setw(2) << bi << " (" << m[0] << "," << m[1] << "," << m[2] << "," << m[3]
                     << ") -> status=" << (o.status==10 ? "SAT!!" : o.status==20 ? "UNSAT" : "TIMEOUT")
                     << " t=" << fixed << setprecision(2) << o.elapsed_sec << "s"
                     << " pcuts=" << o.partial_cuts << " mcuts=" << o.model_cuts
                     << " avg_core=" << setprecision(2) << o.avg_cut << "\n" << flush;
            }
        }
        return 0;
    }

    return 0;
}
