import numpy as np
import math
from itertools import combinations

def partitions(n, max_val=None):
    if max_val is None:
        max_val = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_val), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def generate_syt(lam):
    """Generate all Standard Young Tableaux of shape lam as tuples of (row, col) positions for 1..n."""
    n = sum(lam)
    res = []
    # Build by filling 1..n
    rows = [0] * len(lam)
    pos = [None] * n
    def backtrack(k):
        if k == n:
            res.append(tuple(pos))
            return
        for r in range(len(lam)):
            if rows[r] < lam[r] and (r == 0 or rows[r] < rows[r - 1]):
                c = rows[r]
                rows[r] += 1
                pos[k] = (r, c)
                backtrack(k + 1)
                rows[r] -= 1
    backtrack(0)
    return res

def adjacent_transposition_matrices(lam):
    """Build YOF matrices for s_i = (i, i+1), 0 <= i < n-1 (0-indexed vertices)."""
    n = sum(lam)
    syts = generate_syt(lam)
    d = len(syts)
    idx = {t: i for i, t in enumerate(syts)}
    mats = []
    for k in range(n - 1):
        M = np.zeros((d, d), dtype=np.float64)
        for ti, t in enumerate(syts):
            r1, c1 = t[k]
            r2, c2 = t[k + 1]
            # axial distance = content(k+1) - content(k)
            rho = (c2 - r2) - (c1 - r1)
            M[ti, ti] = 1.0 / rho
            if r1 != r2 and c1 != c2:
                # swap k and k+1
                t2 = list(t)
                t2[k], t2[k + 1] = t2[k + 1], t2[k]
                t2 = tuple(t2)
                if t2 in idx:
                    tj = idx[t2]
                    M[ti, tj] = math.sqrt(1.0 - 1.0 / (rho * rho))
        mats.append(M)
    return mats

def transposition_matrices(lam):
    """Build YOF matrices for all transpositions (i, j), 0 <= i < j < n."""
    n = sum(lam)
    adj = adjacent_transposition_matrices(lam)
    d = adj[0].shape[0] if adj else 1
    T = {}
    for i in range(n - 1):
        T[(i, i + 1)] = adj[i]
    for length in range(2, n):
        for i in range(n - length):
            j = i + length
            # (i, j) = (j-1, j) (i, j-1) (j-1, j)
            s = adj[j - 1]
            T[(i, j)] = s @ T[(i, j - 1)] @ s
    return T

def graph_B_spectra(n, edges, T_cache):
    m = len(edges)
    spec = {}
    for lam, T in T_cache.items():
        d = next(iter(T.values())).shape[0]
        A = np.zeros((d, d), dtype=np.float64)
        for u, v in edges:
            if u > v: u, v = v, u
            A += T[(u, v)]
        B = m * np.eye(d) - A
        evals = np.linalg.eigvalsh(B)
        spec[lam] = evals
    return spec

# Build cache for n=6
n = 6
T6 = {lam: transposition_matrices(lam) for lam in partitions(n)}
print("Built YOF for n=6, dims:", {lam: next(iter(T.values())).shape[0] for lam, T in T6.items()})

# Test on several 6-vertex graphs: P6, C6, K1,5, and two Laplacian-cospectral or degree-different graphs
graphs = {
    "P6": [(0,1),(1,2),(2,3),(3,4),(4,5)],
    "C6": [(0,1),(1,2),(2,3),(3,4),(4,5),(5,0)],
    "K3_3": [(0,3),(0,4),(0,5),(1,3),(1,4),(1,5),(2,3),(2,4),(2,5)],
    "K1_5": [(0,1),(0,2),(0,3),(0,4),(0,5)],
    "C4_2pend": [(0,1),(1,2),(2,3),(3,0),(0,4),(1,5)],
    "K4_2pend": [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3),(0,4),(1,5)],
}

for name, edges in graphs.items():
    spec = graph_B_spectra(n, edges, T6)
    print(f"\n=== {name} (m={len(edges)}) ===")
    for lam in [(5,1), (4,2), (3,2,1), (2,2,1,1)]:
        ev = np.round(spec[lam], 4)
        print(f"  {str(lam):14s}: {ev}")
    # Check alternating sum of traces of B^r on fat hooks: -(4,2) + (3,2,1) - (2,2,1,1) + (6) + (1^6)
    print("  Alternating fat-hook + triv + sgn power sums S_r = sum c_lam tr(B^r):")
    for r in range(1, 7):
        val = (0.0**r) + (2*len(edges))**r
        val += -np.sum(spec[(4,2)]**r) + np.sum(spec[(3,2,1)]**r) - np.sum(spec[(2,2,1,1)]**r)
        print(f"    r={r}: {val:.6f}")
