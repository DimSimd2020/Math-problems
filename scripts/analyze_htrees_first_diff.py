from collections import defaultdict
from itertools import combinations

def htree_canonical(a, b, s, c, d):
    p1 = (min(a, b), max(a, b))
    p2 = (min(c, d), max(c, d))
    if p1 > p2:
        p1, p2 = p2, p1
    return (p1[0], p1[1], s, p2[0], p2[1])

def htree_subtrees_by_edges(a, b, s, c, d, max_e):
    """
    Count ALL connected subtrees of H(a,b; s; c,d) by isomorphism type, grouped by number of edges e <= max_e.
    Subtree types in an H-tree:
      ('P', k) for path of k edges (1 <= k <= max_e)
      ('S', x, y, z) for 3-spider with x <= y <= z, x+y+z = k
      ('H', x, y, s0, z, w) for sub-H-tree (canonical), x+y+s0+z+w = k
    """
    res = [defaultdict(int) for _ in range(max_e + 1)]
    # 1. Paths via exact BFS
    n = a + b + c + d + s + 1
    adj = [[] for _ in range(n)]
    for i in range(s):
        adj[i].append(i+1); adj[i+1].append(i)
    nxt = s + 1
    for root, L in [(0, a), (0, b), (s, c), (s, d)]:
        prev = root
        for _ in range(L):
            adj[prev].append(nxt); adj[nxt].append(prev)
            prev = nxt; nxt += 1
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = [src]
        for x in q:
            if dist[x] == max_e: continue
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    res[dist[y]][('P', dist[y])] += 1
                    q.append(y)
    for k in range(1, max_e + 1):
        res[k][('P', k)] //= 2

    # 2. Spiders rooted at u (branches a, b, and central s + {c, d}) and at v (c, d, and s + {a, b})
    def add_spiders(l1, l2, s0, r1, r2):
        # number of paths of length z >= 1 along central branch
        def cent_ways(z):
            if z <= s0: return 1
            return (1 if z <= s0 + r1 else 0) + (1 if z <= s0 + r2 else 0)
        for x in range(1, min(l1, max_e - 2) + 1):
            for y in range(1, min(l2, max_e - 1 - x) + 1):
                for z in range(1, max_e - x - y + 1):
                    w = cent_ways(z)
                    if w:
                        k = x + y + z
                        t = tuple(sorted((x, y, z)))
                        res[k][('S',) + t] += w
    add_spiders(a, b, s, c, d)
    add_spiders(c, d, s, a, b)

    # 3. Sub-H-trees: must use central path s, plus 1<=x<=a, 1<=y<=b, 1<=z<=c, 1<=w<=d
    if s + 4 <= max_e:
        for x in range(1, min(a, max_e - s - 3) + 1):
            for y in range(1, min(b, max_e - s - 2 - x) + 1):
                for z in range(1, min(c, max_e - s - 1 - x - y) + 1):
                    for w in range(1, min(d, max_e - s - x - y - z) + 1):
                        k = x + y + s + z + w
                        res[k][('H',) + htree_canonical(x, y, s, z, w)] += 1
    return res

# Check pairs of H-trees with same n: what is the pattern at the first differing edge count k0?
for n in [10, 12, 14, 16]:
    e = n - 1
    htrees = sorted({
        htree_canonical(a, b, s, c, d)
        for s in range(1, e - 3)
        for a in range(1, e - s - 2)
        for b in range(a, e - s - 1 - a)
        for c in range(1, e - s - a - b)
        for d in [e - s - a - b - c] if d >= c
    })
    subs = {h: htree_subtrees_by_edges(*h, e) for h in htrees}
    # Check if ANY two H-trees have mixed signs at their FIRST differing edge count k0!
    mixed = []
    max_num_diff_types = 0
    for i in range(len(htrees)):
        h1 = htrees[i]
        for j in range(i + 1, len(htrees)):
            h2 = htrees[j]
            for k in range(1, e + 1):
                d1, d2 = subs[h1][k], subs[h2][k]
                if d1 != d2:
                    all_keys = set(d1) | set(d2)
                    diffs = {key: d1.get(key, 0) - d2.get(key, 0) for key in all_keys if d1.get(key, 0) != d2.get(key, 0)}
                    max_num_diff_types = max(max_num_diff_types, len(diffs))
                    vals = list(diffs.values())
                    if any(v > 0 for v in vals) and any(v < 0 for v in vals):
                        mixed.append((h1, h2, k, diffs))
                    break
    print(f"n={n:2d}: #H={len(htrees):3d}, max diff types at k0 = {max_num_diff_types}, #mixed-sign pairs at k0 = {len(mixed)}")
    for item in mixed[:5]:
        print("   mixed:", item)
