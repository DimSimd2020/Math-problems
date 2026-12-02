import numpy as np
from collections import Counter, defaultdict
import random
from itertools import combinations

def reduced_multiset_mod_p(evals, p, tol=1e-5):
    """
    Given nonzero Laplacian eigenvalues (sorted positive floats),
    compute the canonical reduced multiset S_red mod p under the rule:
    p copies of x -> 1 copy of p*x.
    """
    # Cluster equal floats
    clusters = []
    for x in sorted(evals):
        if x < tol: continue
        if clusters and abs(x - clusters[-1][0]) < tol:
            clusters[-1][1] += 1
        else:
            clusters.append([x, 1])
    # Represent as dict of rounded keys -> count, iteratively collapse counts >= p
    # Use high precision rounding (5 decimals)
    d = defaultdict(int)
    for x, c in clusters:
        d[round(x, 5)] += c
    changed = True
    while changed:
        changed = False
        for k in list(d.keys()):
            if d[k] >= p:
                q = d[k] // p
                d[k] %= p
                if d[k] == 0:
                    del d[k]
                # find existing key near p*k
                pk = round(p * k, 5)
                matched = None
                for k2 in d:
                    if abs(k2 - pk) < 1e-4:
                        matched = k2
                        break
                if matched is not None:
                    d[matched] += q
                else:
                    d[pk] += q
                changed = True
                break
    return tuple(sorted((k, v) for k, v in d.items() if v > 0))

def check_frobenius_collisions(n, p, samples=100000):
    rng = random.Random(123)
    all_e = list(combinations(range(n), 2))
    by_sred = defaultdict(list)
    seen_lspec = set()
    for _ in range(samples):
        m = rng.randint(n - 1, len(all_e))
        edges = rng.sample(all_e, m)
        adj = [0] * n
        for u, v in edges:
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        vis = 1; q = [0]
        while q:
            u = q.pop()
            nb = adj[u] & ~vis
            while nb:
                v = (nb & -nb).bit_length() - 1
                vis |= 1 << v; q.append(v); nb &= nb - 1
        if vis != (1 << n) - 1: continue
        L = np.zeros((n, n))
        for u, v in edges:
            L[u,u]+=1; L[v,v]+=1; L[u,v]-=1; L[v,u]-=1
        ev = tuple(np.round(np.linalg.eigvalsh(L), 5))
        if ev in seen_lspec: continue
        seen_lspec.add(ev)
        sred = reduced_multiset_mod_p(ev[1:], p)
        p2 = sum(bin(adj[i]).count('1')**2 for i in range(n))
        K3 = sum(bin(adj[u]&adj[v]).count('1') for u,v in edges)//3
        by_sred[(m, sred)].append((ev[1:], p2, K3, edges))
    colls = [(k, v) for k, v in by_sred.items() if len(v) > 1]
    print(f"n={n}, p={p}: unique L-specs sampled={len(seen_lspec)}, Frobenius collisions (same m & S_red, diff L-spec)={len(colls)}")
    same_m4_a = 0
    for (m, sred), lst in colls:
        # check if any pair in lst also has same a(G) and same 6*K3 - P3 (equiv p2 - 12*K3)
        for i in range(len(lst)):
            for j in range(i+1, len(lst)):
                ev1, p2_1, k3_1, _ = lst[i]
                ev2, p2_2, k3_2, _ = lst[j]
                if abs(ev1[0] - ev2[0]) < 1e-4 and (p2_1 - 12*k3_1) == (p2_2 - 12*k3_2):
                    same_m4_a += 1
                    if same_m4_a <= 5:
                        print(f"   HARD Frobenius collision (same m, S_red, a(G), M4): m={m}")
                        print(f"     G1: L={ev1} p2={p2_1} K3={k3_1}")
                        print(f"     G2: L={ev2} p2={p2_2} K3={k3_2}")
    print(f"   Total hard collisions (also matching a(G) and M4): {same_m4_a}")

check_frobenius_collisions(8, 2, 80000)
check_frobenius_collisions(9, 3, 80000)
