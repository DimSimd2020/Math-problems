#include <iostream>
#include <vector>
#include <random>
#include <algorithm>
#include <cstdint>

using u64 = uint64_t;

struct Graph {
    int n;
    u64 adj[64];
};

// Check if i(G) <= bound (returns true if there EXISTS an independent dominating set of size <= bound)
bool has_ind_dom_le(const Graph& g, u64 avail, u64 excl, int cur, int bound) {
    if (cur > bound) return false;
    if (avail == 0) return excl == 0;
    // Lower bound: can we cover `excl`? Wait: every vertex in `excl` must have a neighbor in `avail`!
    for (u64 t = excl; t; t &= t - 1) {
        int x = __builtin_ctzll(t);
        if ((g.adj[x] & avail) == 0) return false;
    }
    if (cur == bound) return false;
    // Branch on the vertex in `excl` with fewest neighbors in `avail` (if any), else pivot in `avail`
    u64 branch = 0;
    int best_d = 100;
    for (u64 t = excl; t; t &= t - 1) {
        int x = __builtin_ctzll(t);
        u64 nb = g.adj[x] & avail;
        int d = __builtin_popcountll(nb);
        if (d < best_d) { best_d = d; branch = nb; if (d == 1) break; }
    }
    if (branch == 0) {
        // Pick pivot u in avail minimizing |N(u) & avail| + 1
        for (u64 t = avail; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            u64 nb = (g.adj[u] | (1ULL << u)) & avail;
            int d = __builtin_popcountll(nb);
            if (d < best_d) { best_d = d; branch = nb; if (d == 1) break; }
        }
    }
    u64 av = avail, ex = excl;
    while (branch) {
        int v = __builtin_ctzll(branch);
        branch &= branch - 1;
        u64 kill = g.adj[v] | (1ULL << v);
        if (has_ind_dom_le(g, av & ~kill, ex & ~kill, cur + 1, bound)) return true;
        av &= ~(1ULL << v);
        ex |= (1ULL << v);
    }
    return false;
}

int exact_ind_dom(const Graph& g, int max_k) {
    u64 all = (1ULL << g.n) - 1;
    for (int k = 1; k <= max_k; ++k) {
        if (has_ind_dom_le(g, all, 0, 0, k)) return k;
    }
    return max_k + 1;
}

int main() {
    std::mt19937_64 rng(42);
    // Test planted matching M of size k, independent set I of size m = 2(r-1)k / r (n = 2k + m <= 60)
    struct Params { int r, k, m; };
    std::vector<Params> configs = {
        {3, 3, 4}, {3, 6, 8}, {3, 9, 12}, {3, 12, 16}, {3, 15, 20},
        {4, 4, 6}, {4, 6, 9}, {4, 8, 12}, {4, 10, 15}, {4, 12, 18},
        {5, 5, 8}, {5, 10, 16}, {5, 15, 24},
        {6, 6, 10}, {6, 9, 15}, {6, 12, 20},
        {7, 7, 12}, {7, 14, 24}
    };
    for (auto [r, k, m] : configs) {
        int n = 2 * k + m;
        if (n > 62) continue;
        int trials = (n <= 30) ? 5000 : 1000;
        int found = 0;
        int max_i = 0;
        for (int tr = 0; tr < trials; ++tr) {
            // Generate random simple bipartite graph between V(M) (deg r-1) and I (deg r)
            std::vector<int> left_stubs, right_stubs;
            for (int v = 0; v < 2 * k; ++v)
                for (int t = 0; t < r - 1; ++t) left_stubs.push_back(v);
            for (int v = 0; v < m; ++v)
                for (int t = 0; t < r; ++t) right_stubs.push_back(2 * k + v);
            std::shuffle(right_stubs.begin(), right_stubs.end(), rng);
            Graph g; g.n = n;
            for (int i = 0; i < n; ++i) g.adj[i] = 0;
            for (int j = 0; j < k; ++j) {
                g.adj[2*j] |= (1ULL << (2*j + 1));
                g.adj[2*j + 1] |= (1ULL << (2*j));
            }
            bool simple = true;
            for (size_t e = 0; e < left_stubs.size(); ++e) {
                int u = left_stubs[e], v = right_stubs[e];
                if ((g.adj[u] >> v) & 1) { simple = false; break; }
                g.adj[u] |= (1ULL << v);
                g.adj[v] |= (1ULL << u);
            }
            if (!simple) continue;
            // Notice M is a maximal matching of size k, so mu*(G) <= k!
            // If !has_ind_dom_le(g, all, 0, 0, k), then i(G) >= k + 1 > k >= mu*(G) -> COUNTEREXAMPLE!!
            u64 all = (1ULL << n) - 1;
            if (!has_ind_dom_le(g, all, 0, 0, k)) {
                int idom = exact_ind_dom(g, n);
                std::cout << "BOOM!! COUNTEREXAMPLE TO TXGRAFFITI CONJ 3!! r=" << r
                          << " n=" << n << " mu*<=" << k << " i(G)=" << idom << "\n";
                for (int u = 0; u < n; ++u) {
                    std::cout << u << ":";
                    for (int v = 0; v < n; ++v) if ((g.adj[u] >> v) & 1) std::cout << " " << v;
                    std::cout << "\n";
                }
                return 0;
            }
            ++found;
        }
        std::cout << "r=" << r << " k=" << k << " m=" << m << " n=" << n << " tested=" << found << " simple graphs: none\n";
    }
    return 0;
}
