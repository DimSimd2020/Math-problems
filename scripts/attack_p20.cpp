#include <bits/stdc++.h>
using namespace std;

// Fast Dijkstra/BFS-like Apery set computation for 4-generated numerical semigroup <n1, n2, n3, n4>.
// Returns: -1 if not minimal 4-gen or gcd != 1; else fills pf and returns CR violations count.
struct Result {
    bool valid;
    int t;
    int cr_viol;
    int F;
    vector<int> pf;
};

static inline int gcd4(int a, int b, int c, int d) {
    return std::gcd(std::gcd(a, b), std::gcd(c, d));
}

Result eval4(int n1, int n2, int n3, int n4, vector<int>& ap, vector<int>& q) {
    Result res{false, 0, 999, 0, {}};
    if (!(1 < n1 && n1 < n2 && n2 < n3 && n3 < n4)) return res;
    if (gcd4(n1, n2, n3, n4) != 1) return res;
    // Quick minimality checks
    if (n2 % n1 == 0 || n3 % n1 == 0 || n4 % n1 == 0) return res;

    const int INF = 1e9;
    ap.assign(n1, INF);
    ap[0] = 0;
    // Check n2, n3, n4 minimality using incremental Apery sets:
    // Step 1: <n1, n2>
    // Wait: simpler & fast: compute Apery of <n1, n2, n3, n4> via SPFA/Dijkstra,
    // and verify n3 not in <n1, n2> and n4 not in <n1, n2, n3>!
    // First check n3 in <n1, n2>:
    for (int x = 0; x * n2 <= n3; ++x) {
        if ((n3 - x * n2) % n1 == 0) return res;
    }
    // Check n4 in <n1, n2, n3>:
    for (int y = 0; y * n3 <= n4; ++y) {
        int rem = n4 - y * n3;
        for (int x = 0; x * n2 <= rem; ++x) {
            if ((rem - x * n2) % n1 == 0) return res;
        }
    }

    // Compute Apery(S, n1) via Dijkstra on Z/n1Z
    using P = pair<int, int>;
    priority_queue<P, vector<P>, greater<P>> pq;
    pq.push({0, 0});
    int g[3] = {n2, n3, n4};
    while (!pq.empty()) {
        auto [d, r] = pq.top(); pq.pop();
        if (d > ap[r]) continue;
        for (int j = 0; j < 3; ++j) {
            int nr = r + g[j];
            if (nr >= n1) nr %= n1;
            int nd = d + g[j];
            if (nd < ap[nr]) {
                ap[nr] = nd;
                pq.push({nd, nr});
            }
        }
    }

    auto inS = [&](int x) -> bool {
        if (x < 0) return false;
        return x >= ap[x % n1];
    };

    int F = -1;
    for (int r = 1; r < n1; ++r) {
        int f = ap[r] - n1;
        // f + n1 = ap[r] is in S; check f + n2, f + n3, f + n4
        if (inS(f + n2) && inS(f + n3) && inS(f + n4)) {
            res.pf.push_back(f);
            if (f > F) F = f;
        }
    }
    res.valid = true;
    res.t = (int)res.pf.size();
    res.F = F;
    int viol = 0;
    for (int f : res.pf) {
        if (!inS(n1 + F - f)) viol++;
    }
    res.cr_viol = viol;
    return res;
}

int main() {
    vector<int> ap, q;
    int max_t_cr = 0;
    vector<array<int,4>> t4_examples;

    // 1. Test Bresinsky / Backelin / FGH high-type families
    cout << "=== Testing classic high-type families for CR ===\n";
    // Backelin-like: <s, s+a, k*s+b, k*s+c>
    for (int s = 5; s <= 120; ++s) {
        for (int a = 1; a <= 8; ++a) {
            for (int k = 1; k <= 5; ++k) {
                for (int b = 1; b < s && b <= 20; ++b) {
                    for (int c = b + 1; c < s && c <= 25; ++c) {
                        auto r = eval4(s, s + a, k * s + b, k * s + c, ap, q);
                        if (r.valid && r.cr_viol == 0) {
                            if (r.t > max_t_cr) {
                                max_t_cr = r.t;
                                cout << "NEW MAX t=" << r.t << " S=<" << s << "," << s+a << "," << k*s+b << "," << k*s+c << "> F=" << r.F << " PF=";
                                for (int f : r.pf) cout << f << " ";
                                cout << "\n";
                            }
                            if (r.t >= 5) {
                                cout << "!!! COUNTEREXAMPLE t=" << r.t << " S=<" << s << "," << s+a << "," << k*s+b << "," << k*s+c << ">\n";
                            }
                            if (r.t == 4 && t4_examples.size() < 20) {
                                t4_examples.push_back({s, s+a, k*s+b, k*s+c});
                            }
                        }
                    }
                }
            }
        }
    }

    // 2. Massive random + hill-climbing search across wide parameter ranges (n1 up to 300, n4 up to 2000)
    cout << "=== Random + local search (2,000,000 samples) ===\n";
    mt19937 rng(42);
    long long valid_cnt = 0, cr_cnt = 0, t4_cnt = 0, t5_any = 0, t5_v1 = 0;
    array<int,4> best_t5_v1 = {0,0,0,0};
    for (int iter = 0; iter < 2000000; ++iter) {
        int n1, n2, n3, n4;
        int mode = iter % 4;
        if (mode == 0) {
            n1 = uniform_int_distribution<int>(10, 80)(rng);
            n2 = n1 + uniform_int_distribution<int>(1, 30)(rng);
            n3 = n2 + uniform_int_distribution<int>(1, 60)(rng);
            n4 = n3 + uniform_int_distribution<int>(1, 150)(rng);
        } else if (mode == 1) {
            n1 = uniform_int_distribution<int>(15, 250)(rng);
            n2 = n1 + uniform_int_distribution<int>(1, 15)(rng);
            n3 = n2 + uniform_int_distribution<int>(1, 30)(rng);
            n4 = n3 + uniform_int_distribution<int>(1, 400)(rng);
        } else if (mode == 2) {
            // Near arithmetic / Bresinsky: two small gaps, two large
            n1 = uniform_int_distribution<int>(12, 150)(rng);
            n2 = n1 + uniform_int_distribution<int>(1, 10)(rng);
            int mult = uniform_int_distribution<int>(2, 6)(rng);
            n3 = mult * n1 + uniform_int_distribution<int>(1, n1 - 1)(rng);
            n4 = n3 + uniform_int_distribution<int>(1, 20)(rng);
        } else {
            // Completely spread out
            n1 = uniform_int_distribution<int>(12, 200)(rng);
            n2 = uniform_int_distribution<int>(n1 + 1, 3 * n1)(rng);
            n3 = uniform_int_distribution<int>(n2 + 1, 5 * n1)(rng);
            n4 = uniform_int_distribution<int>(n3 + 1, 8 * n1)(rng);
        }
        auto r = eval4(n1, n2, n3, n4, ap, q);
        if (!r.valid) continue;
        valid_cnt++;
        if (r.t >= 5) {
            t5_any++;
            if (r.cr_viol == 1) {
                t5_v1++;
                best_t5_v1 = {n1, n2, n3, n4};
            }
        }
        if (r.cr_viol == 0) {
            cr_cnt++;
            if (r.t == 4) {
                t4_cnt++;
                if (t4_examples.size() < 25) t4_examples.push_back({n1, n2, n3, n4});
            }
            if (r.t > max_t_cr) {
                max_t_cr = r.t;
                cout << "NEW MAX t=" << r.t << " S=<" << n1 << "," << n2 << "," << n3 << "," << n4 << "> F=" << r.F << " PF=";
                for (int f : r.pf) cout << f << " ";
                cout << "\n";
            }
        }
    }
    cout << "Summary: valid=" << valid_cnt << " CR=" << cr_cnt << " CR_t4=" << t4_cnt
         << " any_t>=5=" << t5_any << " (with cr_viol=1: " << t5_v1 << ") max_t_CR=" << max_t_cr << "\n";
    if (t5_v1 > 0) {
        cout << "Sample t>=5 with cr_viol=1: <" << best_t5_v1[0] << "," << best_t5_v1[1] << "," << best_t5_v1[2] << "," << best_t5_v1[3] << ">\n";
    }
    cout << "Sample CR t=4 semigroups:\n";
    for (auto& g : t4_examples) {
        auto r = eval4(g[0], g[1], g[2], g[3], ap, q);
        cout << "  <" << g[0] << "," << g[1] << "," << g[2] << "," << g[3] << "> F=" << r.F << " PF=[";
        for (size_t i = 0; i < r.pf.size(); ++i) cout << (i?",":"") << r.pf[i];
        cout << "]\n";
    }
    return 0;
}
