from itertools import permutations
from collections import defaultdict
import math

def compute_tilde_c_tree(n_verts, edges):
    """
    Compute exact top-degree cumulant coefficient tilde_c_{2e}(T) for a tree T
    using the exact formula:
      tilde_c_{2e}(T) = sum_{w in DOW(T)} [t^1] chi_{X(w)}(t)
    For small e <= 5, enumerate DOW(T) up to fixing first occurrences order = 1, 2, ..., e
    and multiplying by e! (since relabeling edges permutes words, wait: edges of T are NOT symmetric,
    Wait: fixing the order of FIRST occurrences of the e edges doesn't depend on edge identities if we sum over all e! assignments,
    OR simply enumerate all (2e)!/2^e double-occurrence words on {0..e-1}!).
    Even faster: generate all (2e-1)!! pairings of {0..2e-1}, and for each pairing sum over e! assignments
    Wait: for e=4, (2*4-1)!! * 4! = 105 * 24 = 2520 words; for e=5, 945 * 120 = 113400 words.
    Even simpler: for a tree T, compute Z_T(x) directly by DP on S_n? For n=6, 6! = 720, DP takes 0.01 sec!
    """
    # Let's do exact DP on S_{n_verts} to get M_{2r}(T)/n! for all subgraphs of T, then inclusion-exclusion on log Z!
    # Wait: even better, compute [t^1] chi_{X(w)}(t) directly AND cross-check with inclusion-exclusion on log Z_H(x)!!
    e = len(edges)
    # Adjacency in line graph L(T):
    line_adj = [0] * e
    for i in range(e):
        for j in range(i + 1, e):
            if set(edges[i]) & set(edges[j]):
                line_adj[i] |= (1 << j)
                line_adj[j] |= (1 << i)
    
    # Cache [t^1] chi_H(t) by bitmask of edges of L(T)
    line_edges = [(i, j) for i in range(e) for j in range(i + 1, e) if (line_adj[i] >> j) & 1]
    L_m = len(line_edges)
    
    # Compute [t^1] chi_H(t) via deletion-contraction (memoized on edge mask of graph on e vertices)
    # Wait: better, compute chromatic poly linear coeff via Tutte / deletion-contraction on small graph
    memo_chi1 = {}
    def chi1(n_v, edge_list):
        # canonical key: sorted edges on 0..n_v-1
        if n_v == 1:
            return 1
        # check connected
        adj = [0] * n_v
        for u, v in edge_list:
            adj[u] |= (1 << v)
            adj[v] |= (1 << u)
        vis = 1
        q = [0]
        while q:
            u = q.pop()
            nb = adj[u] & ~vis
            while nb:
                v = (nb & -nb).bit_length() - 1
                vis |= (1 << v)
                q.append(v)
                nb &= nb - 1
        if vis != (1 << n_v) - 1:
            return 0
        if len(edge_list) == n_v - 1:
            return (-1) ** (n_v - 1)
        key = (n_v, tuple(edge_list))
        if key in memo_chi1:
            return memo_chi1[key]
        # pick an edge (u, v): chi(G) = chi(G - e) - chi(G / e)
        u, v = edge_list[-1]
        rest = edge_list[:-1]
        val_del = chi1(n_v, rest)
        # contract u and v (merge v into u, relabel vertices > v down by 1)
        new_edges = set()
        for a, b in rest:
            if a == v: a = u
            if b == v: b = u
            if a == b: continue
            if a > v: a -= 1
            if b > v: b -= 1
            if a > b: a, b = b, a
            new_edges.add((a, b))
        val_con = chi1(n_v - 1, sorted(new_edges))
        res = val_del - val_con
        memo_chi1[key] = res
        return res

    # Generate all matchings of 0..2e-1 (ordered by left endpoint: first pair has left=0, etc.)
    # Wait: a DOW is a matching of {0..2e-1} + a bijection from the e pairs to {0..e-1}.
    # In a matching represented as list of e pairs (l_k, r_k) with l_0 < l_1 < ... < l_{e-1}:
    # Pair p and pair q cross iff l_p < l_q < r_p < r_q (for p < q).
    matchings = []
    def gen_match(used_mask, cur):
        if used_mask == (1 << (2 * e)) - 1:
            matchings.append(tuple(cur))
            return
        # first unused
        first = 0
        while (used_mask >> first) & 1:
            first += 1
        for second in range(first + 1, 2 * e):
            if not ((used_mask >> second) & 1):
                cur.append((first, second))
                gen_match(used_mask | (1 << first) | (1 << second), cur)
                cur.pop()
    gen_match(0, [])
    
    # Group matchings by their crossing graph on {0..e-1} (as bitmask of pairs)
    # Then sum over permutations assigning tree edges to {0..e-1}
    total = 0
    for m in matchings:
        # crossing matrix of this matching on 0..e-1
        cross = [[False] * e for _ in range(e)]
        for p in range(e):
            lp, rp = m[p]
            for q in range(p + 1, e):
                lq, rq = m[q]
                if lp < lq < rp < rq:
                    cross[p][q] = cross[q][p] = True
        for perm in permutations(range(e)):
            # edge i of T is assigned to pair perm[i]
            x_edges = []
            for i, j in line_edges:
                if cross[perm[i]][perm[j]]:
                    x_edges.append((i, j))
            total += chi1(e, x_edges)
    return total

# Test on all trees with e <= 5 edges!
trees = [
    ("K2", 2, [(0,1)]),
    ("P3", 3, [(0,1),(1,2)]),
    ("K1,3", 4, [(0,1),(0,2),(0,3)]),
    ("P4", 4, [(0,1),(1,2),(2,3)]),
    ("K1,4", 5, [(0,1),(0,2),(0,3),(0,4)]),
    ("Chair", 5, [(0,1),(0,2),(0,3),(3,4)]),
    ("P5", 5, [(0,1),(1,2),(2,3),(3,4)]),
    ("K1,5", 6, [(0,1),(0,2),(0,3),(0,4),(0,5)]),
    ("S(2,1,1,1)", 6, [(0,1),(0,2),(0,3),(0,4),(4,5)]),
    ("DS=H(1,1;1;1,1)", 6, [(0,1),(0,2),(0,3),(3,4),(3,5)]),
    ("S(3,1,1)", 6, [(0,1),(0,2),(0,3),(3,4),(4,5)]),
    ("S(2,2,1)", 6, [(0,1),(0,2),(2,3),(0,4),(4,5)]),
    ("P6", 6, [(0,1),(1,2),(2,3),(3,4),(4,5)]),
]

for name, nv, edges in trees:
    tc = compute_tilde_c_tree(nv, edges)
    print(f"{name:16s} (e={len(edges)}): tilde_c_{2*len(edges)} = {tc}")
