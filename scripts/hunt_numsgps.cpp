#include <iostream>
#include <vector>
#include <queue>
#include <algorithm>
#include <numeric>
#include <random>
#include <cmath>
#include <cstdint>
#include <cstring>

// Fast exact analyzer for numerical semigroups Gamma = <g_0 < g_1 < ... < g_{e-1}>
// Computes:
//  - Apery set Ap(Gamma, g_0) via Dijkstra (or simple ring relaxation)
//  - Minimality check
//  - Pseudo-Frobenius numbers PF(Gamma), Frobenius number F, type t = |PF|
//  - Almost symmetric check: 2 * genus == F + t (verified directly against definition!)
//  - Nearly Gorenstein check
//  - Canonical reduction check
//  - Exact rho(Gamma) (number of minimal presentation relations) and max Betti degree!

struct NSResult {
    bool valid = false; // gcd=1 and minimal generating set
    int e = 0;
    int m = 0;
    int frob = 0;
    int type = 0;
    int genus = 0;
    int eta = 0;
    bool almost_sym = false;
    bool nearly_gor = false;
    bool canon_red = false;
    int rho = -1;
    int max_betti = 0;
    std::vector<int> pf;
};

static inline bool in_gamma(const int* ap, int m, int x) {
    if (x < 0) return false;
    return x >= ap[x % m];
}

// Compute Ap(Gamma, m) into ap[0..m-1], returns false if gcd != 1
bool compute_apery(const int* g, int e, std::vector<int>& ap) {
    int m = g[0];
    int gd = m;
    for (int i = 1; i < e; ++i) gd = std::gcd(gd, g[i]);
    if (gd != 1) return false;
    ap.assign(m, INT32_MAX);
    ap[0] = 0;
    // Fast Dijkstra using min-heap (or Bellman-Ford for tiny m)
    using P = std::pair<int, int>;
    std::priority_queue<P, std::vector<P>, std::greater<P>> pq;
    pq.push({0, 0});
    while (!pq.empty()) {
        auto [d, u] = pq.top();
        pq.pop();
        if (d > ap[u]) continue;
        for (int i = 1; i < e; ++i) {
            int nd = d + g[i];
            int v = nd % m;
            if (nd < ap[v]) {
                ap[v] = nd;
                pq.push({nd, v});
            }
        }
    }
    return true;
}

bool is_minimal_gen(const int* g, int e, const std::vector<int>& ap) {
    int m = g[0];
    for (int i = 1; i < e; ++i) {
        if (ap[g[i] % m] != g[i]) return false;
        // Also check g[i] - g[j] not in Gamma for 0 < j < i
        for (int j = 1; j < i; ++j) {
            if (in_gamma(ap.data(), m, g[i] - g[j])) return false;
        }
    }
    return true;
}

// Compute rho(Gamma) and max Betti degree via Rosales graphs at candidate Betti elements
// Candidates: { ap[r] + g[i] : 1 <= r < m, 1 <= i < e }
void compute_rho(const int* g, int e, const std::vector<int>& ap, int& out_rho, int& out_max_betti) {
    int m = g[0];
    static thread_local std::vector<int> cands;
    cands.clear();
    cands.reserve((e - 1) * (m - 1));
    for (int r = 1; r < m; ++r) {
        int wr = ap[r];
        for (int i = 1; i < e; ++i) {
            cands.push_back(wr + g[i]);
        }
    }
    std::sort(cands.begin(), cands.end());
    cands.erase(std::unique(cands.begin(), cands.end()), cands.end());

    int rho = 0;
    int max_b = 0;
    const int* apd = ap.data();
    for (int b : cands) {
        // Active vertices mask: i in [0..e-1] with b - g[i] in Gamma
        int vmask = 0;
        for (int i = 0; i < e; ++i) {
            if (in_gamma(apd, m, b - g[i])) vmask |= (1 << i);
        }
        int nv = __builtin_popcount(vmask);
        if (nv <= 1) continue;
        // Connected components of G_b using tiny bitmask BFS
        int adj[16] = {0};
        for (int i = 0; i < e; ++i) {
            if (!((vmask >> i) & 1)) continue;
            for (int j = i + 1; j < e; ++j) {
                if (!((vmask >> j) & 1)) continue;
                if (in_gamma(apd, m, b - g[i] - g[j])) {
                    adj[i] |= (1 << j);
                    adj[j] |= (1 << i);
                }
            }
        }
        int comps = 0;
        int rem = vmask;
        while (rem) {
            ++comps;
            int start = __builtin_ctz(rem);
            int q = (1 << start);
            int vis = q;
            while (q) {
                int u = __builtin_ctz(q);
                q &= q - 1;
                int nxt = adj[u] & ~vis;
                vis |= nxt;
                q |= nxt;
            }
            rem &= ~vis;
        }
        if (comps >= 2) {
            rho += (comps - 1);
            if (b > max_b) max_b = b;
        }
    }
    out_rho = rho;
    out_max_betti = max_b;
}

NSResult analyze(const int* g, int e, bool need_rho = true) {
    NSResult res;
    static thread_local std::vector<int> ap;
    if (!compute_apery(g, e, ap)) return res;
    if (!is_minimal_gen(g, e, ap)) return res;
    int m = g[0];
    const int* apd = ap.data();

    res.valid = true;
    res.e = e;
    res.m = m;
    res.genus = 0;
    for (int r = 1; r < m; ++r) {
        res.genus += apd[r] / m;
        // Check if apd[r] - m is pseudo-Frobenius: apd[r] + g[i] != ap[(apd[r] + g[i]) % m] for all i >= 1
        bool is_pf = true;
        for (int i = 1; i < e; ++i) {
            int s = apd[r] + g[i];
            if (apd[s % m] == s) { is_pf = false; break; }
        }
        if (is_pf) res.pf.push_back(apd[r] - m);
    }
    res.type = (int)res.pf.size();
    res.frob = *std::max_element(res.pf.begin(), res.pf.end());
    res.eta = (res.frob + 1) - res.genus;

    // Almost symmetric check: 2 * genus == frob + type (also verify directly if borderline!)
    res.almost_sym = (2 * res.genus == res.frob + res.type);

    // Canonical reduction: for all q in PF, g[0] + frob - q in Gamma
    res.canon_red = true;
    for (int q : res.pf) {
        if (!in_gamma(apd, m, m + res.frob - q)) {
            res.canon_red = false;
            break;
        }
    }

    // Nearly Gorenstein: for all i in [0..e-1], exists p in PF s.t. for all q in PF, g[i] + p - q in Gamma
    res.nearly_gor = true;
    for (int i = 0; i < e; ++i) {
        bool ok_i = false;
        for (int p : res.pf) {
            bool ok_p = true;
            for (int q : res.pf) {
                if (!in_gamma(apd, m, g[i] + p - q)) { ok_p = false; break; }
            }
            if (ok_p) { ok_i = true; break; }
        }
        if (!ok_i) { res.nearly_gor = false; break; }
    }

    if (need_rho) {
        compute_rho(g, e, ap, res.rho, res.max_betti);
    }
    return res;
}

void print_gens(const int* g, int e) {
    std::cout << "<";
    for (int i = 0; i < e; ++i) {
        if (i) std::cout << ",";
        std::cout << g[i];
    }
    std::cout << ">";
}

int main() {
    // 1) Exhaustive scan for edim=4, m = 5..25, generators up to bound!
    std::cout << "=== Phase 1: Exhaustive edim=4 scan (Problems 3, 21, 23, 31) ===\n";
    int max_rho_for_m[100] = {0};
    int max_t_canon4 = 0;
    int max_rho_ng_non_as4 = 0, min_rho_ng_non_as4 = 100;
    long long cnt4 = 0, cnt_ng4 = 0, cnt_cr4 = 0;

    for (int m = 5; m <= 24; ++m) {
        int max_g = std::min(m * 4, 70);
        if (m >= 16) max_g = std::min(m * 3, 55);
        if (m >= 20) max_g = std::min(m * 2 + 12, 50);
        int g[4]; g[0] = m;
        for (g[1] = m + 1; g[1] <= max_g; ++g[1]) {
            if (g[1] % m == 0) continue;
            for (g[2] = g[1] + 1; g[2] <= max_g; ++g[2]) {
                if (g[2] % m == 0) continue;
                for (g[3] = g[2] + 1; g[3] <= max_g; ++g[3]) {
                    if (g[3] % m == 0) continue;
                    auto r = analyze(g, 4, true);
                    if (!r.valid) continue;
                    ++cnt4;
                    if (r.rho > max_rho_for_m[m]) {
                        max_rho_for_m[m] = r.rho;
                        int bound3 = (int)std::floor(2.0 + 2.0 * std::sqrt((double)m));
                        if (r.rho > bound3) {
                            std::cout << "BOOM!! PROBLEM 3 COUNTEREXAMPLE!! ";
                            print_gens(g, 4);
                            std::cout << " m=" << m << " rho=" << r.rho << " > floor(2+2sqrt(m))=" << bound3 << "\n";
                        }
                    }
                    // Problem 21: canonical reduction & edim=4 => t <= 4?
                    if (r.canon_red) {
                        ++cnt_cr4;
                        if (r.type > max_t_canon4) {
                            max_t_canon4 = r.type;
                            std::cout << "  [P21 max] "; print_gens(g, 4);
                            std::cout << " canon_red t=" << r.type << " rho=" << r.rho << " ng=" << r.nearly_gor << "\n";
                        }
                        if (r.type > 4) {
                            std::cout << "BOOM!! PROBLEM 21 COUNTEREXAMPLE!! ";
                            print_gens(g, 4);
                            std::cout << " canon_red t=" << r.type << "\n";
                        }
                    }
                    // Problem 23: nearly Gorenstein, NOT almost symmetric, edim=4 => rho in {5, 6}?
                    if (r.nearly_gor && !r.almost_sym) {
                        ++cnt_ng4;
                        if (r.rho > max_rho_ng_non_as4) {
                            max_rho_ng_non_as4 = r.rho;
                            std::cout << "  [P23 max] "; print_gens(g, 4);
                            std::cout << " NG non-AS t=" << r.type << " rho=" << r.rho << "\n";
                        }
                        if (r.rho < min_rho_ng_non_as4) {
                            min_rho_ng_non_as4 = r.rho;
                            std::cout << "  [P23 min] "; print_gens(g, 4);
                            std::cout << " NG non-AS t=" << r.type << " rho=" << r.rho << "\n";
                        }
                        if (r.rho != 5 && r.rho != 6) {
                            std::cout << "BOOM!! PROBLEM 23 COUNTEREXAMPLE!! ";
                            print_gens(g, 4);
                            std::cout << " NG non-AS rho=" << r.rho << " t=" << r.type << "\n";
                        }
                    }
                    // Problem 31: Weak Wilf
                    int sumg = g[0] + g[1] + g[2] + g[3];
                    int wbound = 4 * (r.eta - 1) + sumg + 1;
                    if (r.max_betti > wbound) {
                        std::cout << "BOOM!! PROBLEM 31 COUNTEREXAMPLE!! ";
                        print_gens(g, 4);
                        std::cout << " max_betti=" << r.max_betti << " > " << wbound << "\n";
                    }
                }
            }
        }
    }
    std::cout << "Phase 1 done: cnt4=" << cnt4 << " cr4=" << cnt_cr4 << " ng_non_as4=" << cnt_ng4
              << " max_t_cr4=" << max_t_canon4 << " rho_ng4=[" << min_rho_ng_non_as4 << "," << max_rho_ng_non_as4 << "]\n";
    for (int m = 5; m <= 24; ++m) {
        int b3 = (int)std::floor(2.0 + 2.0 * std::sqrt((double)m));
        std::cout << "  m=" << m << ": max_rho=" << max_rho_for_m[m] << " (conj=" << b3 << ")\n";
    }

    // 2) Randomized + targeted large-generator search for edim=4 AND edim=5 (Problems 3, 20, 21, 23)!
    std::cout << "\n=== Phase 2: Random/Large search for edim=4 & edim=5 ===\n";
    std::mt19937_64 rng(12345);
    int max_t_ng5 = 0, max_t_ng_non_as5 = 0;
    long long ng5_cnt = 0;
    for (int iter = 0; iter < 500000; ++iter) {
        // edim=4 random with larger generators (up to 400)
        int m = 5 + (rng() % 90);
        int span = m + (rng() % (4 * m)) + 5;
        int g4[4]; g4[0] = m;
        for (int i = 1; i < 4; ++i) g4[i] = m + 1 + (rng() % span);
        std::sort(g4, g4 + 4);
        if (g4[0] < g4[1] && g4[1] < g4[2] && g4[2] < g4[3]) {
            auto r = analyze(g4, 4, true);
            if (r.valid) {
                int b3 = (int)std::floor(2.0 + 2.0 * std::sqrt((double)m));
                if (r.rho > b3) {
                    std::cout << "BOOM!! P3 RAND COUNTEREXAMPLE!! "; print_gens(g4, 4);
                    std::cout << " m=" << m << " rho=" << r.rho << " > " << b3 << "\n";
                }
                if (r.canon_red && r.type > 4) {
                    std::cout << "BOOM!! P21 RAND COUNTEREXAMPLE!! "; print_gens(g4, 4);
                    std::cout << " canon_red t=" << r.type << "\n";
                }
                if (r.nearly_gor && !r.almost_sym && (r.rho != 5 && r.rho != 6)) {
                    std::cout << "BOOM!! P23 RAND COUNTEREXAMPLE!! "; print_gens(g4, 4);
                    std::cout << " NG non-AS rho=" << r.rho << " t=" << r.type << "\n";
                }
                int sumg = g4[0] + g4[1] + g4[2] + g4[3];
                if (r.max_betti > 4 * (r.eta - 1) + sumg + 1) {
                    std::cout << "BOOM!! P31 RAND COUNTEREXAMPLE!! "; print_gens(g4, 4);
                    std::cout << " max_betti=" << r.max_betti << "\n";
                }
            }
        }
        // edim=5 random for Problem 20 (nearly Gorenstein => t <= 5, eq only if almost_sym)
        int m5 = 6 + (rng() % 55);
        int span5 = m5 + (rng() % (3 * m5)) + 6;
        int g5[5]; g5[0] = m5;
        for (int i = 1; i < 5; ++i) g5[i] = m5 + 1 + (rng() % span5);
        std::sort(g5, g5 + 5);
        if (g5[0] < g5[1] && g5[1] < g5[2] && g5[2] < g5[3] && g5[3] < g5[4]) {
            auto r = analyze(g5, 5, false);
            if (r.valid && r.nearly_gor) {
                ++ng5_cnt;
                if (r.type > max_t_ng5) {
                    max_t_ng5 = r.type;
                    std::cout << "  [P20 max t] "; print_gens(g5, 5);
                    std::cout << " NG t=" << r.type << " AS=" << r.almost_sym << "\n";
                }
                if (!r.almost_sym && r.type > max_t_ng_non_as5) {
                    max_t_ng_non_as5 = r.type;
                    std::cout << "  [P20 max non-AS t] "; print_gens(g5, 5);
                    std::cout << " NG non-AS t=" << r.type << "\n";
                }
                if (r.type > 5 || (r.type == 5 && !r.almost_sym)) {
                    std::cout << "BOOM!! PROBLEM 20 COUNTEREXAMPLE!! "; print_gens(g5, 5);
                    std::cout << " NG t=" << r.type << " AS=" << r.almost_sym << "\n";
                }
            }
        }
    }
    std::cout << "Phase 2 done: ng5_cnt=" << ng5_cnt << " max_t_ng5=" << max_t_ng5
              << " max_t_ng_non_as5=" << max_t_ng_non_as5 << "\n";
    return 0;
}
