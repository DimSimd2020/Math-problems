import sys
sys.path.append(r'E:\OpenProblems\Math22\scripts')
from collections import defaultdict
import numpy as np
from itertools import combinations

# Part 1: Check ALL pairs of H-trees up to n=26 for mixed-sign first differences at k0!
# Optimize: instead of building BFS for every H-tree, compute paths directly from Q_H(z)!!
def htree_canonical(a, b, s, c, d):
    p1 = (min(a, b), max(a, b))
    p2 = (min(c, d), max(c, d))
    if p1 > p2: p1, p2 = p2, p1
    return (p1[0], p1[1], s, p2[0], p2[1])

def htree_paths_fast(a, b, s, c, d, max_e):
    # (1-z)^2 (n + 2 sum_{k>=1} N_{P_{k+1}} z^k) = n(1-z^2) - 2z(1+z) + z^2 (6 + 2 Q_H(z))
    # => N_{P_{k+3}} - 2 N_{P_{k+2}} + N_{P_{k+1}} = [z^k] Q_H(z) for k >= 1
    # Initial: N_{P_2} = e, N_{P_3} = e + 1 = n
    e = a + b + s + c + d
    n = e + 1
    Q = [0] * (max_e + 5)
    def addQ(idx, val):
        if idx < len(Q): Q[idx] += val
    addQ(s, 1)
    for x in (a, b, c, d):
        addQ(x, -1)
        addQ(x + s, -1)
    addQ(a + b, 1)
    addQ(c + d, 1)
    for x in (a, b):
        for y in (c, d):
            addQ(x + y + s, 1)
    # P[k] = N_{P_{k+1}} (number of paths of length k edges)
    P = [0] * (max_e + 1)
    if max_e >= 1: P[1] = e
    if max_e >= 2: P[2] = n
    for k in range(3, max_e + 1):
        # k = j + 2 => j = k - 2 >= 1
        P[k] = 2 * P[k - 1] - P[k - 2] + Q[k - 2]
    return P

def htree_subtrees_fast(a, b, s, c, d, max_k):
    res = [defaultdict(int) for _ in range(max_k + 1)]
    P = htree_paths_fast(a, b, s, c, d, max_k)
    for k in range(1, max_k + 1):
        if P[k]: res[k][('P', k)] = P[k]
    def add_sp(l1, l2, s0, r1, r2):
        for x in range(1, min(l1, max_k - 2) + 1):
            for y in range(1, min(l2, max_k - 1 - x) + 1):
                for z in range(1, max_k - x - y + 1):
                    w = 1 if z <= s0 else ((1 if z <= s0 + r1 else 0) + (1 if z <= s0 + r2 else 0))
                    if w:
                        t = tuple(sorted((x, y, z)))
                        res[x + y + z][('S',) + t] += w
    add_sp(a, b, s, c, d)
    add_sp(c, d, s, a, b)
    if s + 4 <= max_k:
        for x in range(1, min(a, max_k - s - 3) + 1):
            for y in range(1, min(b, max_k - s - 2 - x) + 1):
                for z in range(1, min(c, max_k - s - 1 - x - y) + 1):
                    for w in range(1, min(d, max_k - s - x - y - z) + 1):
                        res[x + y + s + z + w][('H',) + htree_canonical(x, y, s, z, w)] += 1
    return res

# Test n = 26 (e = 25), check ALL pairs for unexpected first-diff patterns!
n = 26
e = n - 1
htrees = sorted({
    htree_canonical(a, b, s, c, d)
    for s in range(1, e - 3)
    for a in range(1, e - s - 2)
    for b in range(a, e - s - 1 - a)
    for c in range(1, e - s - a - b)
    for d in [e - s - a - b - c] if d >= c
})
print(f"n={n}: #H-trees={len(htrees)}")
# Partition recursively by k = 1, 2, ..., e to avoid O(N^2)!
def check_groups(group, k, bad_examples):
    if len(group) <= 1 or k > e:
        return
    # Compute layer k for each h in group
    buckets = defaultdict(list)
    layer = {}
    for h in group:
        # compute ONLY layer k!
        a, b, s, c, d = h
        dk = defaultdict(int)
        P = htree_paths_fast(a, b, s, c, d, k)
        if P[k]: dk[('P', k)] = P[k]
        for (l1, l2, s0, r1, r2) in [(a,b,s,c,d), (c,d,s,a,b)]:
            for x in range(1, min(l1, k - 2) + 1):
                for y in range(1, min(l2, k - 1 - x) + 1):
                    z = k - x - y
                    if z >= 1:
                        w = 1 if z <= s0 else ((1 if z <= s0 + r1 else 0) + (1 if z <= s0 + r2 else 0))
                        if w:
                            dk[('S',) + tuple(sorted((x, y, z)))] += w
        if s + 4 <= k:
            for x in range(1, min(a, k - s - 3) + 1):
                for y in range(1, min(b, k - s - 2 - x) + 1):
                    for z in range(1, min(c, k - s - 1 - x - y) + 1):
                        w = k - s - x - y - z
                        if 1 <= w <= d:
                            dk[('H',) + htree_canonical(x, y, s, z, w)] += 1
        sig = tuple(sorted(dk.items()))
        layer[h] = dk
        buckets[sig].append(h)
    # Check pairs across different buckets!
    bsigs = list(buckets.keys())
    for i in range(len(bsigs)):
        h1 = buckets[bsigs[i]][0]
        d1 = layer[h1]
        for j in range(i + 1, len(bsigs)):
            h2 = buckets[bsigs[j]][0]
            d2 = layer[h2]
            keys = sorted(set(d1) | set(d2))
            diffs = [(key, d1.get(key,0) - d2.get(key,0)) for key in keys if d1.get(key,0) != d2.get(key,0)]
            vals = [v for _, v in diffs]
            if any(v > 0 for v in vals) and any(v < 0 for v in vals):
                # Check if NOT of the form {P, S(1,1,k-2), S(1,r,k-1-r)}!
                allowed = True
                sp_non_11 = []
                for key, v in diffs:
                    if key[0] == 'H':
                        allowed = False
                    elif key[0] == 'S':
                        if key[1] != 1:
                            allowed = False
                        elif key[2] != 1:
                            sp_non_11.append((key, v))
                if len(sp_non_11) > 1:
                    allowed = False
                if not allowed:
                    bad_examples.append((k, h1, h2, diffs))
    for grp in buckets.values():
        if len(grp) > 1:
            check_groups(grp, k + 1, bad_examples)

bad = []
check_groups(htrees, 3, bad)
print(f"Exceptions to {{P, S(1,1,k-2), at most one S(1,r,k-1-r)}} at n={n}: {len(bad)}")
for item in bad[:10]:
    print("  EXCEPTION:", item)
