import numpy as np
from itertools import combinations
from collections import defaultdict

def laplacian_spec(n, edges):
    L = np.zeros((n, n), dtype=np.float64)
    for u, v in edges:
        L[u, u] += 1
        L[v, v] += 1
        L[u, v] -= 1
        L[v, u] -= 1
    ev = np.linalg.eigvalsh(L)
    return tuple(np.round(ev, 6))

def token2_laplacian_spec(n, edges):
    verts = list(combinations(range(n), 2))
    idx = {v: i for i, v in enumerate(verts)}
    N = len(verts)
    L = np.zeros((N, N), dtype=np.float64)
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    for i, (a, b) in enumerate(verts):
        # move a to c != b
        for c in adj[a]:
            if c != b:
                nb = (c, b) if c < b else (b, c)
                j = idx[nb]
                L[i, j] -= 1
                L[i, i] += 1
        for c in adj[b]:
            if c != a:
                nb = (a, c) if a < c else (c, a)
                j = idx[nb]
                L[i, j] -= 1
                L[i, i] += 1
    ev = np.linalg.eigvalsh(L)
    return tuple(np.round(ev, 6))

def deg_seq(n, edges):
    d = [0] * n
    for u, v in edges:
        d[u] += 1
        d[v] += 1
    return tuple(sorted(d, reverse=True))

def count_small_subgraphs(n, edges):
    # Count K3, C4, K4-e, K4, P3, K13, P4
    adj = [0] * n
    for u, v in edges:
        adj[u] |= (1 << v)
        adj[v] |= (1 << u)
    m = len(edges)
    degs = [bin(adj[i]).count('1') for i in range(n)]
    P3 = sum(d * (d - 1) // 2 for d in degs)
    K13 = sum(d * (d - 1) * (d - 2) // 6 for d in degs)
    K3 = 0
    for u, v in edges:
        K3 += bin(adj[u] & adj[v]).count('1')
    K3 //= 3
    # C4: sum over unordered pairs {u, v} of C(common(u,v), 2), divided by 2
    C4 = 0
    for u in range(n):
        for v in range(u + 1, n):
            c = bin(adj[u] & adj[v]).count('1')
            C4 += c * (c - 1) // 2
    C4 //= 2
    # K4-e and K4
    K4 = 0
    K4e = 0
    for u, v in edges:
        common = adj[u] & adj[v]
        c = bin(common).count('1')
        K4e += c * (c - 1) // 2
        # count edges inside common
        w_list = [w for w in range(n) if (common >> w) & 1]
        for i in range(len(w_list)):
            for j in range(i + 1, len(w_list)):
                if (adj[w_list[i]] >> w_list[j]) & 1:
                    K4 += 1
    K4 //= 6
    K4e -= 6 * K4 # wait: each K4 has 6 edges, each edge has 2 common neighbors -> C(2,2)=1 per edge = 6
    # Wait: in K4, there are 6 non-induced copies of K4-e! And K4e above counted for each edge u-v the pairs of common neighbors -> for a K4-e, ONLY the central edge has 2 common neighbors (1 time); for a K4, ALL 6 edges have 2 common neighbors (6 times)!
    # So K4e (BEFORE subtracting 6*K4) IS the non-induced count N_{K4-e}!
    K4e_nonind = K4e + 6 * K4
    return dict(m=m, P3=P3, K3=K3, K13=K13, C4=C4, K4e=K4e_nonind, K4=K4)

# 1. Generate all non-isomorphic trees up to n=13 using Prüfer or Wright-Richmond-Odlyzko-McKay?
# Easier: generate rooted trees by DP, then canonical free trees!
def gen_rooted_trees(max_n):
    # canonical representation of rooted tree: sorted tuple of children reps
    rooted = {1: [()]}
    for n in range(2, max_n + 1):
        res = []
        # partition n-1 into sizes s1 >= s2 >= ...
        def build(rem, max_s, min_idx_for_same, cur):
            if rem == 0:
                res.append(tuple(cur))
                return
            for s in range(min(rem, max_s), 0, -1):
                start = min_idx_for_same if s == max_s else 0
                for idx in range(start, len(rooted[s])):
                    cur.append(rooted[s][idx])
                    build(rem - s, s, idx, cur)
                    cur.pop()
        build(n - 1, n - 1, 0, [])
        rooted[n] = res
    return rooted

def rooted_to_edges(rep, start_id=0):
    edges = []
    nxt = start_id + 1
    for child in rep:
        edges.append((start_id, nxt))
        c_edges, nxt = rooted_to_edges(child, nxt)
        edges.extend(c_edges)
    return edges, nxt

def canonical_free_tree(n, edges):
    # find center(s) by peeling leaves
    adj = [set() for _ in range(n)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    rem = set(range(n))
    deg = [len(adj[i]) for i in range(n)]
    while len(rem) > 2:
        leaves = [u for u in rem if deg[u] <= 1]
        for u in leaves:
            rem.remove(u)
            for v in adj[u]:
                deg[v] -= 1
    def encode(u, p):
        return tuple(sorted(encode(v, u) for v in adj[u] if v != p))
    return min(encode(c, -1) for c in rem)

rooted = gen_rooted_trees(13)
for n in [9, 10, 11, 12, 13]:
    seen = set()
    trees = []
    # A free tree on n vertices is either rooted at unique centroid (all subtrees < n/2) or bicentroid (two rooted trees of size n/2)
    # Just deduplicate rooted[n] via canonical_free_tree for fast small n
    for rep in rooted[n]:
        edges, _ = rooted_to_edges(rep)
        can = canonical_free_tree(n, edges)
        if can not in seen:
            seen.add(can)
            trees.append(edges)
    lspec_groups = defaultdict(list)
    for t in trees:
        lspec_groups[laplacian_spec(n, t)].append(t)
    lcospec = [g for g in lspec_groups.values() if len(g) > 1]
    deg_diff = 0
    f2_coll = 0
    for g in lcospec:
        if len(set(deg_seq(n, t) for t in g)) > 1:
            deg_diff += 1
        f2s = [token2_laplacian_spec(n, t) for t in g]
        if len(set(f2s)) < len(f2s):
            f2_coll += 1
    print(f"Trees n={n:2d}: total={len(trees):4d}, L-cospec groups={len(lcospec):3d}, deg-diff groups={deg_diff:2d}, F2-cospec collisions={f2_coll}")
    if n <= 12 and deg_diff > 0:
        for g in lcospec:
            ds = [deg_seq(n, t) for t in g]
            if len(set(ds)) > 1:
                print(f"   Example L-cospec trees with diff degs (n={n}): {ds}")
                break

# 2. Check Chang graphs vs T(8) (SRG(28, 12, 6, 4)) for M6 invariant 6*C4 + 11*K4e + 8*K4
# T(8) is line graph of K8
verts_t8 = list(combinations(range(8), 2))
edges_t8 = []
for i in range(28):
    for j in range(i + 1, 28):
        if set(verts_t8[i]) & set(verts_t8[j]):
            edges_t8.append((i, j))
c_t8 = count_small_subgraphs(28, edges_t8)
print("\nT(8) counts:", c_t8, "M6_comb=", 6*c_t8['C4'] + 11*c_t8['K4e'] + 8*c_t8['K4'])

# Chang graphs are Seidel switches of T(8) with respect to:
# (1) a 4-matching in K8: {01, 23, 45, 67}
# (2) an 8-cycle in K8: {01,12,23,34,45,56,67,70}
# (3) K3 union C5 in K8: {01,12,20, 34,45,56,67,73}
def seidel_switch(n, edges, S):
    es = set(edges)
    new_edges = []
    for i in range(n):
        for j in range(i + 1, n):
            in_e = (i, j) in es
            if (i in S) != (j in S):
                if not in_e:
                    new_edges.append((i, j))
            else:
                if in_e:
                    new_edges.append((i, j))
    return new_edges

v_idx = {v: i for i, v in enumerate(verts_t8)}
chang_sets = {
    "Chang1 (4K2)": {v_idx[(0,1)], v_idx[(2,3)], v_idx[(4,5)], v_idx[(6,7)]},
    "Chang2 (C8)": {v_idx[tuple(sorted((i,(i+1)%8)))] for i in range(8)},
    "Chang3 (K3+C5)": {v_idx[(0,1)], v_idx[(1,2)], v_idx[(0,2)], v_idx[(3,4)], v_idx[(4,5)], v_idx[(5,6)], v_idx[(6,7)], v_idx[(3,7)]},
}
for name, S in chang_sets.items():
    e_ch = seidel_switch(28, edges_t8, S)
    c_ch = count_small_subgraphs(28, e_ch)
    print(f"{name:15s}: {c_ch} M6_comb={6*c_ch['C4'] + 11*c_ch['K4e'] + 8*c_ch['K4']}")
