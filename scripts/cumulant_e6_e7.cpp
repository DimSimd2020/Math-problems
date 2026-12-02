#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdint>
#include <string>

// Exact computation of tilde_c_{2e}(T) for trees up to e=7 using int128 DP on S_{e+1}
using i128 = __int128_t;

void print_i128(i128 x) {
    if (x < 0) { std::cout << "-"; x = -x; }
    if (x == 0) { std::cout << "0"; return; }
    std::string s;
    while (x > 0) { s.push_back('0' + int(x % 10)); x /= 10; }
    std::reverse(s.begin(), s.end());
    std::cout << s;
}

// Compute tilde_c_{2e}(T) for a tree on n = e+1 vertices
i128 compute_tilde_c(int n, const std::vector<std::pair<int,int>>& edges) {
    int e = (int)edges.size();
    int K = 2 * e;
    // Map permutations of 0..n-1 to indices 0..n!-1 via Lehmer code
    int fact[10]; fact[0] = 1;
    for (int i = 1; i <= n; ++i) fact[i] = fact[i-1] * i;
    int N = fact[n];
    auto perm_to_id = [&](const std::vector<int>& p) {
        int id = 0;
        for (int i = 0; i < n; ++i) {
            int smaller = 0;
            for (int j = i + 1; j < n; ++j) if (p[j] < p[i]) ++smaller;
            id += smaller * fact[n - 1 - i];
        }
        return id;
    };
    std::vector<std::vector<int>> perms(N, std::vector<int>(n));
    {
        std::vector<int> p(n);
        std::iota(p.begin(), p.end(), 0);
        int idx = 0;
        do { perms[idx++] = p; } while (std::next_permutation(p.begin(), p.end()));
    }
    // Precompute swaps for each edge
    std::vector<std::vector<int>> sw(e, std::vector<int>(N));
    for (int ei = 0; ei < e; ++ei) {
        int u = edges[ei].first, v = edges[ei].second;
        for (int i = 0; i < N; ++i) {
            auto p = perms[i];
            std::swap(p[u], p[v]);
            sw[ei][i] = perm_to_id(p);
        }
    }
    // Precompute binomial coefficients up to K
    std::vector<std::vector<i128>> C(K + 1, std::vector<i128>(K + 1, 0));
    for (int i = 0; i <= K; ++i) {
        C[i][0] = 1;
        for (int j = 1; j <= i; ++j) C[i][j] = C[i-1][j-1] + C[i-1][j];
    }

    // Notice for a subset H of edges: we only need m_0, m_2, ..., m_{2e}!
    // Wait: m_{2r} = sum_{p} (dp_r[p])^2 !! That cuts DP steps in HALF (only e steps instead of 2e)!!
    // Even better: for odd/even, dp_k[p] = # words of length k reaching p, so m_{2r} = sum_p dp_r[p]^2!
    // Check: word of length 2r with prod 1 = w1 * w2 where prod(w1) = p and prod(w2) = p^{-1}.
    // Since edges are involutions, # words of length r with prod = p^{-1} equals # reversed words with prod = p!
    // So m_{2r} = sum_p (dp_r[p])^2 !!
    std::vector<i128> dp(N), ndp(N);
    i128 total = 0;
    for (int mask = 0; mask < (1 << e); ++mask) {
        int pop = __builtin_popcount(mask);
        // Compute m[0..K] for this subset
        std::vector<i128> m(K + 1, 0);
        m[0] = 1;
        if (pop > 0) {
            std::fill(dp.begin(), dp.end(), 0);
            dp[0] = 1;
            std::vector<int> active;
            for (int ei = 0; ei < e; ++ei) if ((mask >> ei) & 1) active.push_back(ei);
            // Only track nonzero states? For speed, simple array is fine up to N=40320
            for (int step = 1; step <= e; ++step) {
                std::fill(ndp.begin(), ndp.end(), 0);
                for (int ei : active) {
                    const auto& s = sw[ei];
                    for (int i = 0; i < N; ++i) {
                        if (dp[i]) ndp[s[i]] += dp[i];
                    }
                }
                dp.swap(ndp);
                i128 sumsq = 0;
                for (int i = 0; i < N; ++i) if (dp[i]) sumsq += dp[i] * dp[i];
                m[2 * step] = sumsq;
            }
        }
        // Compute kap[K] from m[0..K]
        std::vector<i128> kap(K + 1, 0);
        for (int k = 2; k <= K; k += 2) {
            i128 s = m[k];
            for (int j = 2; j < k; j += 2) {
                s -= C[k - 1][j - 1] * kap[j] * m[k - j];
            }
            kap[k] = s;
        }
        if ((e - pop) % 2 == 0) total += kap[K];
        else total -= kap[K];
    }
    return total;
}

std::vector<std::pair<int,int>> make_spider(int a, int b, int c) {
    std::vector<std::pair<int,int>> edges;
    int nxt = 1;
    for (int L : {a, b, c}) {
        int prev = 0;
        for (int i = 0; i < L; ++i) { edges.push_back({prev, nxt}); prev = nxt++; }
    }
    return edges;
}

std::vector<std::pair<int,int>> make_path(int e) {
    std::vector<std::pair<int,int>> edges;
    for (int i = 0; i < e; ++i) edges.push_back({i, i + 1});
    return edges;
}

int main() {
    // e = 6
    struct Case { std::string name; int n; std::vector<std::pair<int,int>> edges; };
    std::vector<Case> cases = {
        {"P7 (e=6)", 7, make_path(6)},
        {"S(1,1,4)", 7, make_spider(1, 1, 4)},
        {"S(1,2,3)", 7, make_spider(1, 2, 3)},
        {"S(2,2,2)", 7, make_spider(2, 2, 2)},
        {"P8 (e=7)", 8, make_path(7)},
        {"S(1,1,5)", 8, make_spider(1, 1, 5)},
        {"S(1,2,4)", 8, make_spider(1, 2, 4)},
        {"S(1,3,3)", 8, make_spider(1, 3, 3)},
    };
    for (auto& cs : cases) {
        i128 val = compute_tilde_c(cs.n, cs.edges);
        std::cout << cs.name << " : ";
        print_i128(val);
        std::cout << "\n";
    }
    return 0;
}
