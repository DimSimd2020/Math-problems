#include <iostream>
#include <vector>
#include <queue>
#include <algorithm>
#include <numeric>
#include <random>
#include <cstdint>

static inline bool in_gamma(const int* ap, int m, int x) {
    if (x < 0) return false;
    return x >= ap[x % m];
}

// Fast BFS/Dijkstra for Apery set
bool compute_apery(const int* g, int e, std::vector<int>& ap) {
    int m = g[0];
    int gd = m;
    for (int i = 1; i < e; ++i) gd = std::gcd(gd, g[i]);
    if (gd != 1) return false;
    ap.assign(m, INT32_MAX);
    ap[0] = 0;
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
        for (int j = 1; j < i; ++j) {
            if (in_gamma(ap.data(), m, g[i] - g[j])) return false;
        }
    }
    return true;
}

struct QuickRes {
    bool valid = false;
    int type = 0, frob = 0, genus = 0;
    bool canon_red = false, nearly_gor = false, almost_sym = false;
    std::vector<int> pf;
};

QuickRes analyze_quick(const int* g, int e) {
    QuickRes res;
    static thread_local std::vector<int> ap;
    if (!compute_apery(g, e, ap)) return res;
    if (!is_minimal_gen(g, e, ap)) return res;
    int m = g[0];
    const int* apd = ap.data();
    res.valid = true;
    for (int r = 1; r < m; ++r) {
        res.genus += apd[r] / m;
        bool is_pf = true;
        for (int i = 1; i < e; ++i) {
            int s = apd[r] + g[i];
            if (apd[s % m] == s) { is_pf = false; break; }
        }
        if (is_pf) res.pf.push_back(apd[r] - m);
    }
    res.type = (int)res.pf.size();
    res.frob = *std::max_element(res.pf.begin(), res.pf.end());
    res.almost_sym = (2 * res.genus == res.frob + res.type);

    res.canon_red = true;
    for (int q : res.pf) {
        if (!in_gamma(apd, m, m + res.frob - q)) { res.canon_red = false; break; }
    }
    if (res.canon_red) {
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
    }
    return res;
}

int main() {
    // 1. Test Backelin-like and <m, m+a, m+b, g4> families for Problem 21 (canon_red, edim=4, t >= 5)!
    std::cout << "=== Searching Problem 21: edim=4, canon_red, t >= 5 ===\n";
    int max_t = 0;
    int p21_hits = 0;
    // Sweep m = 10..60, small offsets a, b, and wide g4!
    for (int m = 10; m <= 60; ++m) {
        for (int a = 1; a <= std::min(m - 1, 15); ++a) {
            for (int b = a + 1; b <= std::min(m - 1, 25); ++b) {
                // Compute Apery of <m, m+a, m+b> first!
                int g3[3] = {m, m + a, m + b};
                std::vector<int> ap3;
                // Wait: gcd(m, m+a, m+b) doesn't have to be 1 because g4 can make gcd=1!
                // Just test g4 from m+b+1 up to min(6*m, 250) in steps or all
                int max_g4 = std::min(5 * m, 220);
                for (int g4 = m + b + 1; g4 <= max_g4; ++g4) {
                    int g[4] = {m, m + a, m + b, g4};
                    auto r = analyze_quick(g, 4);
                    if (!r.valid || !r.canon_red) continue;
                    if (r.type > max_t) {
                        max_t = r.type;
                        std::cout << "  [P21 NEW MAX t=" << r.type << "] <" << g[0] << "," << g[1] << "," << g[2] << "," << g[3]
                                  << "> F=" << r.frob << " NG=" << r.nearly_gor << " PF={";
                        for (size_t i = 0; i < r.pf.size(); ++i) std::cout << (i?",":"") << r.pf[i];
                        std::cout << "}\n";
                    }
                    if (r.type >= 5) {
                        ++p21_hits;
                        if (p21_hits >= 10) goto done_p21_sweep;
                    }
                }
            }
        }
    }
done_p21_sweep:
    std::cout << "Sweep P21 max_t=" << max_t << " hits(t>=5)=" << p21_hits << "\n";

    // Also test Backelin family: <s, s+3, s+3n+1, s+3n+2> and generalizations <s, s+d, s+d*n+r1, s+d*n+r2>!
    std::cout << "=== Testing Backelin-type families for P21 ===\n";
    for (int d = 2; d <= 7; ++d) {
        for (int n = 1; n <= 12; ++n) {
            for (int r1 = 1; r1 < d; ++r1) {
                for (int r2 = r1 + 1; r2 < d; ++r2) {
                    for (int s = d * n + 1; s <= d * (3 * n + 4); ++s) {
                        int g[4] = {s, s + d, s + d * n + r1, s + d * n + r2};
                        std::sort(g, g + 4);
                        if (g[0] == g[1] || g[1] == g[2] || g[2] == g[3]) continue;
                        auto r = analyze_quick(g, 4);
                        if (r.valid && r.canon_red && r.type >= 4) {
                            std::cout << "  [Backelin P21 t=" << r.type << "] <" << g[0] << "," << g[1] << "," << g[2] << "," << g[3] << ">\n";
                            if (r.type >= 5) goto done_backelin;
                        }
                    }
                }
            }
        }
    }
done_backelin:

    // 2. Targeted search for Problem 20: edim=5, nearly Gorenstein, t >= 6 OR (t == 5 && !almost_sym)!
    std::cout << "=== Searching Problem 20: edim=5, nearly Gorenstein ===\n";
    std::mt19937_64 rng(99999);
    int max_t5 = 0, max_t5_non_as = 0;
    long long checked5 = 0, ng5 = 0;
    // Also test gluing/shifting/random with wide generator ranges + small m
    for (int iter = 0; iter < 1500000; ++iter) {
        int m = 6 + (rng() % 70);
        int g[5]; g[0] = m;
        int mode = iter % 3;
        if (mode == 0) {
            // small m, wide generators
            int span = m + (rng() % (5 * m)) + 5;
            for (int i = 1; i < 5; ++i) g[i] = m + 1 + (rng() % span);
        } else if (mode == 1) {
            // arithmetic-like + perturbation
            int d = 1 + (rng() % 12);
            for (int i = 1; i < 5; ++i) g[i] = m + i * d + (int)(rng() % 9) - 4;
            for (int i = 1; i < 5; ++i) if (g[i] <= m) g[i] = m + i;
        } else {
            // 3 close generators + 2 big ones
            g[1] = m + 1 + (rng() % 10);
            g[2] = m + 1 + (rng() % 15);
            g[3] = m + 1 + (rng() % (3 * m));
            g[4] = m + 1 + (rng() % (4 * m));
        }
        std::sort(g, g + 5);
        bool distinct = true;
        for (int i = 0; i < 4; ++i) if (g[i] >= g[i + 1]) distinct = false;
        if (!distinct) continue;
        auto r = analyze_quick(g, 5);
        if (!r.valid) continue;
        ++checked5;
        if (!r.nearly_gor) continue;
        ++ng5;
        if (r.type > max_t5) {
            max_t5 = r.type;
            std::cout << "  [P20 max t=" << r.type << " AS=" << r.almost_sym << "] <"
                      << g[0] << "," << g[1] << "," << g[2] << "," << g[3] << "," << g[4] << ">\n";
        }
        if (!r.almost_sym && r.type > max_t5_non_as) {
            max_t5_non_as = r.type;
            std::cout << "  [P20 max non-AS t=" << r.type << "] <"
                      << g[0] << "," << g[1] << "," << g[2] << "," << g[3] << "," << g[4] << ">\n";
        }
        if (r.type > 5 || (r.type == 5 && !r.almost_sym)) {
            std::cout << "BOOM!! PROBLEM 20 COUNTEREXAMPLE!! <"
                      << g[0] << "," << g[1] << "," << g[2] << "," << g[3] << "," << g[4]
                      << "> t=" << r.type << " AS=" << r.almost_sym << " F=" << r.frob << "\n";
            break;
        }
    }
    std::cout << "P20 done: checked5=" << checked5 << " ng5=" << ng5
              << " max_t5=" << max_t5 << " max_t5_non_as=" << max_t5_non_as << "\n";
    return 0;
}
