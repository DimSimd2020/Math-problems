#include <iostream>
#include <string>
#include <vector>
#include <cstdint>
#include <algorithm>
#include <climits>

// Fast exact solvers for:
// - alpha(G): independence number
// - i(G): independent domination number (min maximal independent set)
// - mu*(G): minimum maximal matching (edge domination number)
// - Z(G): zero forcing number

using u64 = uint64_t;

struct Graph {
    int n;
    u64 adj[64];
};

bool parse_graph6(const std::string& line, Graph& g) {
    if (line.empty()) return false;
    int pos = 0;
    int n = 0;
    if (line[pos] != 126) {
        n = (int)(unsigned char)line[pos++] - 63;
    } else {
        return false; // n <= 62
    }
    g.n = n;
    for (int i = 0; i < n; ++i) g.adj[i] = 0;
    int bit = 0;
    int cur = 0;
    for (int j = 1; j < n; ++j) {
        for (int i = 0; i < j; ++i) {
            if (bit == 0) {
                if (pos >= (int)line.size()) return false;
                cur = (int)(unsigned char)line[pos++] - 63;
                bit = 6;
            }
            --bit;
            if ((cur >> bit) & 1) {
                g.adj[i] |= (1ULL << j);
                g.adj[j] |= (1ULL << i);
            }
        }
    }
    return true;
}

// Compute alpha(G) and i(G) by backtracking over maximal independent sets
void mis_dfs(const Graph& g, u64 avail, u64 excluded, int cur_sz, int& best_alpha, int& best_i) {
    if (avail == 0) {
        // Check if maximal: no vertex in excluded has 0 neighbors in current set?
        // Actually track `undom` directly! Simpler: pass `avail` = candidates with no neighbor in S,
        // `excl` = skipped candidates with no neighbor in S. Maximal iff avail == 0 && excl == 0!
        if (excluded == 0) {
            if (cur_sz > best_alpha) best_alpha = cur_sz;
            if (cur_sz < best_i) best_i = cur_sz;
        }
        return;
    }
    // Pivot: pick u in avail|excluded maximizing |N(u) & avail|
    u64 P = avail | excluded;
    int best_u = -1, best_deg = -1;
    for (u64 t = P; t; t &= t - 1) {
        int u = __builtin_ctzll(t);
        int d = __builtin_popcountll(g.adj[u] & avail);
        if (d > best_deg) { best_deg = d; best_u = u; }
    }
    // Branch on v in avail \ N(best_u) ( Wait: for independent sets, if we pick pivot in P,
    // any maximal independent set must pick either best_u (if in avail) or a neighbor of best_u in avail!
    // That's Bron-Kerbosch on the complement graph, i.e., branch on avail & (adj[best_u] | {best_u})!)
    u64 branch = avail & (g.adj[best_u] | (1ULL << best_u));
    while (branch) {
        int v = __builtin_ctzll(branch);
        branch &= branch - 1;
        u64 kill = g.adj[v] | (1ULL << v);
        mis_dfs(g, avail & ~kill, excluded & ~kill, cur_sz + 1, best_alpha, best_i);
        avail &= ~(1ULL << v);
        excluded |= (1ULL << v);
    }
}

// Compute mu*(G): minimum size of a maximal matching!
// Equivalently: find minimum k such that there is a matching M of size k whose unmatched vertices form an independent set.
struct Edge { int u, v; };

void mmm_dfs(const Graph& g, u64 unmatched, int cur_k, int& best_k) {
    if (cur_k >= best_k) return;
    // Find a vertex u in unmatched that still has an unmatched neighbor!
    // Pick one with minimum number of unmatched neighbors (MRV heuristic)
    int pick_u = -1, min_d = 100;
    for (u64 t = unmatched; t; t &= t - 1) {
        int u = __builtin_ctzll(t);
        u64 nbrs = g.adj[u] & unmatched;
        if (nbrs) {
            int d = __builtin_popcountll(nbrs);
            if (d < min_d) { min_d = d; pick_u = u; if (d == 1) break; }
        }
    }
    if (pick_u == -1) {
        // No edges inside unmatched => maximal matching!
        best_k = cur_k;
        return;
    }
    // Either pick_u is matched to one of its unmatched neighbors v,
    // OR pick_u stays unmatched, in which case ALL of its unmatched neighbors MUST be matched!
    // Better branching: pick an edge (pick_u, v0): in ANY maximal matching, at least one of pick_u or v0 is matched!
    // Even cleaner: branch on matching pick_u with each v in nbrs, PLUS the case where pick_u is left unmatched (which forces all v in nbrs to be matched later - we just remove pick_u from unmatched? NO! Removing pick_u from unmatched would allow its neighbors to stay unmatched!).
    // To handle "leave pick_u unmatched" cleanly, track `must_match` or simply pick an edge (u, v) and branch:
    //   1) match u with some w in adj[u] & unmatched
    //   2) leave u unmatched => EVERY neighbor w in adj[u] & unmatched MUST be matched (to something in unmatched \ {u})!
    // Wait: simplest exact branching: pass `free_mask` (can be left unmatched or matched) and `forced_mask` (disjoint from free_mask, MUST be matched to something in free_mask|forced_mask)!
    (void)pick_u;
}

void mmm_dfs2(const Graph& g, u64 avail, u64 forced, int cur_k, int& best_k) {
    if (cur_k >= best_k) return;
    int fc = __builtin_popcountll(forced);
    if (cur_k + (fc + 1) / 2 >= best_k) return;
    if (forced) {
        // Pick forced vertex with fewest neighbors in avail
        int u = -1, min_d = 100;
        for (u64 t = forced; t; t &= t - 1) {
            int x = __builtin_ctzll(t);
            int d = __builtin_popcountll(g.adj[x] & avail);
            if (d == 0) return; // impossible to match forced vertex x!
            if (d < min_d) { min_d = d; u = x; if (d == 1) break; }
        }
        u64 nbrs = g.adj[u] & avail;
        u64 nav = avail & ~(1ULL << u);
        u64 nfo = forced & ~(1ULL << u);
        while (nbrs) {
            int v = __builtin_ctzll(nbrs);
            nbrs &= nbrs - 1;
            mmm_dfs2(g, nav & ~(1ULL << v), nfo & ~(1ULL << v), cur_k + 1, best_k);
        }
        return;
    }
    // No forced vertices: find a vertex in avail with an edge in avail
    int u = -1, min_d = 100;
    for (u64 t = avail; t; t &= t - 1) {
        int x = __builtin_ctzll(t);
        u64 nb = g.adj[x] & avail;
        if (nb) {
            int d = __builtin_popcountll(nb);
            if (d < min_d) { min_d = d; u = x; if (d == 1) break; }
        }
    }
    if (u == -1) {
        best_k = cur_k;
        return;
    }
    u64 nbrs = g.adj[u] & avail;
    u64 nav = avail & ~(1ULL << u);
    // Branch 1: match u with each v in nbrs
    for (u64 t = nbrs; t; t &= t - 1) {
        int v = __builtin_ctzll(t);
        mmm_dfs2(g, nav & ~(1ULL << v), 0, cur_k + 1, best_k);
    }
    // Branch 2: leave u unmatched => all neighbors of u in nav become forced!
    mmm_dfs2(g, nav, nbrs, cur_k, best_k);
}

// Zero forcing number Z(G) via fast closure + iterative deepening
u64 zf_closure(const Graph& g, u64 blue) {
    bool changed = true;
    u64 all = (1ULL << g.n) - 1;
    while (changed) {
        changed = false;
        u64 white = all ^ blue;
        for (u64 t = blue; t; t &= t - 1) {
            int u = __builtin_ctzll(t);
            u64 wn = g.adj[u] & white;
            if (wn && (wn & (wn - 1)) == 0) {
                blue |= wn;
                white ^= wn;
                changed = true;
            }
        }
    }
    return blue;
}

bool has_zf_set(const Graph& g, u64 blue, int rem, int start_v) {
    u64 all = (1ULL << g.n) - 1;
    blue = zf_closure(g, blue);
    if (blue == all) return true;
    if (rem == 0) return false;
    u64 white = all ^ blue;
    // Lower bound: can we pick `rem` white vertices?
    for (int v = start_v; v < g.n; ++v) {
        if ((white >> v) & 1) {
            if (has_zf_set(g, blue | (1ULL << v), rem - 1, v + 1)) return true;
        }
    }
    return false;
}

int zero_forcing_number(const Graph& g, int start_lb = 1) {
    for (int k = start_lb; k <= g.n; ++k) {
        if (has_zf_set(g, 0, k, 0)) return k;
    }
    return g.n;
}

int main(int argc, char** argv) {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    std::string mode = (argc > 1) ? argv[1] : "conj3";
    std::string line;
    long long count = 0;
    int max_diff = -100;
    std::string best_g6;
    while (std::getline(std::cin, line)) {
        Graph g;
        if (!parse_graph6(line, g)) continue;
        ++count;
        u64 all = (1ULL << g.n) - 1;
        int alpha = 0, ind_dom = g.n + 1;
        mis_dfs(g, all, 0, 0, alpha, ind_dom);
        if (mode == "conj3") {
            int mmm = g.n;
            mmm_dfs2(g, all, 0, 0, mmm);
            int diff = ind_dom - mmm;
            if (diff > max_diff) {
                max_diff = diff;
                best_g6 = line;
            }
            if (ind_dom > mmm) {
                std::cout << "COUNTEREXAMPLE CONJ3! n=" << g.n << " i=" << ind_dom << " mu*=" << mmm << " g6=" << line << "\n";
                return 0;
            }
        } else if (mode == "conj2") {
            // Only need to check if Z(G) > alpha + 1, i.e., NOT has_zf_set(g, 0, alpha + 1, 0)!
            if (!has_zf_set(g, 0, alpha + 1, 0)) {
                int z = zero_forcing_number(g, alpha + 2);
                std::cout << "COUNTEREXAMPLE CONJ2! n=" << g.n << " Z=" << z << " alpha=" << alpha << " g6=" << line << "\n";
                return 0;
            }
        }
    }
    std::cout << "Checked " << count << " graphs (" << mode << "), max(i - mu*)=" << max_diff << " best=" << best_g6 << "\n";
    return 0;
}
