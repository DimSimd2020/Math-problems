import numpy as np
from itertools import combinations
from collections import defaultdict
import sys
sys.path.append(r'E:\OpenProblems\Math22\scripts')
from yof_explore import partitions, transposition_matrices, graph_B_spectra

def all_graphs_n(n):
    # Only feasible for n<=6 directly, for n=7 sample or generate by degree / connected
    edges_all = list(combinations(range(n), 2))
    m_max = len(edges_all)
    # Use canonical check? Better: for n=6 there are 2^15 = 32768 labelled graphs, fast!
    # Filter by simple invariant (sorted degree seq + L-spec)
    by_lspec = defaultdict(list)
    for mask in range(1, 1 << m_max):
        edges = [edges_all[i] for i in range(m_max) if (mask >> i) & 1]
        # check connected
        adj = [0]*n
        for u,v in edges:
            adj[u] |= 1<<v
            adj[v] |= 1<<u
        vis = 1
        q = [0]
        while q:
            u = q.pop()
            nb = adj[u] & ~vis
            while nb:
                v = (nb & -nb).bit_length() - 1
                vis |= 1<<v
                q.append(v)
                nb &= nb - 1
        if vis != (1<<n)-1:
            continue
        L = np.zeros((n,n))
        for u,v in edges:
            L[u,u]+=1; L[v,v]+=1; L[u,v]-=1; L[v,u]-=1
        ev = tuple(np.round(np.linalg.eigvalsh(L), 5))
        ds = tuple(sorted([bin(adj[i]).count('1') for i in range(n)], reverse=True))
        # store one per (ev, ds)
        if not any(d == ds for d, _ in by_lspec[ev]):
            by_lspec[ev].append((ds, edges))
    return by_lspec

by_l6 = all_graphs_n(6)
diff6 = [(ev, lst) for ev, lst in by_l6.items() if len(lst) > 1]
print(f"n=6 connected L-cospec with DIFFERENT degree sequences: {len(diff6)} spectra")
for ev, lst in diff6:
    print("  L-spec:", ev)
    for ds, edges in lst:
        print("    deg:", ds, "edges:", edges)

# For n=7: randomly sample 50000 connected graphs to find L-cospec pairs with different deg sequences!
import random
rng = random.Random(42)
by_l7 = defaultdict(list)
edges_all7 = list(combinations(range(7), 2))
for _ in range(40000):
    m = rng.randint(6, 15)
    edges = rng.sample(edges_all7, m)
    adj = [0]*7
    for u,v in edges:
        adj[u] |= 1<<v; adj[v] |= 1<<u
    vis = 1; q = [0]
    while q:
        u = q.pop()
        nb = adj[u] & ~vis
        while nb:
            v = (nb & -nb).bit_length() - 1
            vis |= 1<<v; q.append(v); nb &= nb - 1
    if vis != (1<<7)-1: continue
    L = np.zeros((7,7))
    for u,v in edges:
        L[u,u]+=1; L[v,v]+=1; L[u,v]-=1; L[v,u]-=1
    ev = tuple(np.round(np.linalg.eigvalsh(L), 5))
    ds = tuple(sorted([bin(adj[i]).count('1') for i in range(7)], reverse=True))
    if not any(d == ds for d, _ in by_l7[ev]):
        by_l7[ev].append((ds, edges))

diff7 = [(ev, lst) for ev, lst in by_l7.items() if len(lst) > 1]
print(f"\nn=7 sampled connected L-cospec with DIFFERENT degree sequences: {len(diff7)} spectra")
for ev, lst in diff7[:5]:
    print("  L-spec:", ev)
    for ds, edges in lst:
        # also compute p2, p3, p4, K3
        adj = [0]*7
        for u,v in edges: adj[u]|=1<<v; adj[v]|=1<<u
        K3 = sum(bin(adj[u]&adj[v]).count('1') for u,v in edges)//3
        p2 = sum(d**2 for d in ds)
        p3 = sum(d**3 for d in ds)
        p4 = sum(d**4 for d in ds)
        print(f"    deg={ds} p2={p2} p3={p3} p4={p4} K3={K3} edges={edges}")
