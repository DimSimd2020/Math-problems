import numpy as np
from itertools import combinations
from collections import defaultdict
import sys
sys.path.append(r'E:\OpenProblems\Math22\scripts')
from check_hard_pairs import gen_rooted_trees, rooted_to_edges, canonical_free_tree, laplacian_spec, token2_laplacian_spec, deg_seq, count_small_subgraphs

# 1. All trees on n=14
rooted = gen_rooted_trees(14)
seen = set()
trees14 = []
for rep in rooted[14]:
    edges, _ = rooted_to_edges(rep)
    can = canonical_free_tree(14, edges)
    if can not in seen:
        seen.add(can)
        trees14.append(edges)

lspec_g = defaultdict(list)
for t in trees14:
    lspec_g[laplacian_spec(14, t)].append(t)
lcospec = [g for g in lspec_g.values() if len(g) > 1]
deg_diff = sum(1 for g in lcospec if len(set(deg_seq(14, t) for t in g)) > 1)
f2_coll = 0
for g in lcospec:
    f2s = [token2_laplacian_spec(14, t) for t in g]
    if len(set(f2s)) < len(f2s):
        f2_coll += 1
print(f"Trees n=14: total={len(trees14)}, L-cospec groups={len(lcospec)}, deg-diff={deg_diff}, F2-collisions={f2_coll}")

# 2. Construct Godsil-McKay switched regular graphs on n=10 and n=12 and check M6 and F2!
import random
rng = random.Random(7)

def gm_switch_pair(n, d, trials=5000):
    """Find non-isomorphic d-regular Godsil-McKay switched pairs on n vertices."""
    # Partition: C of size 4 (regular induced), rest of size n-4 with each vertex having 0, 2, or 4 neighbors in C
    found = []
    seen_specs = set()
    for _ in range(trials):
        # Generate random d-regular graph via configuration model
        stubs = []
        for v in range(n): stubs.extend([v]*d)
        rng.shuffle(stubs)
        adj = [set() for _ in range(n)]
        ok = True
        for i in range(0, len(stubs), 2):
            u, v = stubs[i], stubs[i+1]
            if u == v or v in adj[u]:
                ok = False; break
            adj[u].add(v); adj[v].add(u)
        if not ok: continue
        # Check if any 4-subset C is a GM switching set
        for C in combinations(range(n), 4):
            Cs = set(C)
            # C must induce a regular subgraph
            degs_in_C = [len(adj[u] & Cs) for u in C]
            if len(set(degs_in_C)) != 1: continue
            # Every vertex outside C must have 0, 2, or 4 neighbors in C
            if not all(len(adj[v] & Cs) in (0, 2, 4) for v in range(n) if v not in Cs):
                continue
            # Must have at least one vertex with 2 neighbors in C (otherwise switching is trivial)
            if not any(len(adj[v] & Cs) == 2 for v in range(n) if v not in Cs):
                continue
            # Build switched graph
            edges1 = [(u, v) for u in range(n) for v in adj[u] if u < v]
            adj2 = [set(s) for s in adj]
            for v in range(n):
                if v not in Cs and len(adj[v] & Cs) == 2:
                    for u in C:
                        if u in adj2[v]:
                            adj2[v].remove(u); adj2[u].remove(v)
                        else:
                            adj2[v].add(u); adj2[u].add(v)
            edges2 = [(u, v) for u in range(n) for v in adj2[u] if u < v]
            # Check non-isomorphic via F2 or M6!
            c1 = count_small_subgraphs(n, edges1)
            c2 = count_small_subgraphs(n, edges2)
            ls1 = laplacian_spec(n, edges1)
            ls2 = laplacian_spec(n, edges2)
            assert ls1 == ls2, "GM switch must preserve L-spec of regular graphs!"
            m6_1 = 6*c1['C4'] + 11*c1['K4e'] + 8*c1['K4']
            m6_2 = 6*c2['C4'] + 11*c2['K4e'] + 8*c2['K4']
            f2_1 = token2_laplacian_spec(n, edges1)
            f2_2 = token2_laplacian_spec(n, edges2)
            if f2_1 != f2_2:
                key = (ls1, min(f2_1, f2_2), max(f2_1, f2_2))
                if key not in seen_specs:
                    seen_specs.add(key)
                    found.append((m6_1 == m6_2, c1['K3'], edges1, edges2))
            elif c1 != c2:
                print("WOW!! F2 EQUAL BUT SUBGRAPHS DIFFER!!")
            break
        if len(found) >= 30:
            break
    same_m6 = sum(1 for sm6, _, _, _ in found if sm6)
    tf = sum(1 for _, k3, _, _ in found if k3 == 0)
    print(f"GM-switched {d}-regular on n={n}: found {len(found)} non-iso pairs (all separated by F2!), same M6: {same_m6}, triangle-free: {tf}")

gm_switch_pair(10, 4, 8000)
gm_switch_pair(12, 3, 15000)
gm_switch_pair(12, 4, 8000)
gm_switch_pair(14, 3, 20000)
