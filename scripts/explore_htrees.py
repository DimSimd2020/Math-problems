from collections import defaultdict

def htree_canonical(a, b, s, c, d):
    p1 = (min(a, b), max(a, b))
    p2 = (min(c, d), max(c, d))
    if p1 > p2:
        p1, p2 = p2, p1
    return (p1[0], p1[1], s, p2[0], p2[1])

def count_paths_htree(a, b, s, c, d, k):
    """Number of paths of length k (k edges) in H(a,b; s; c,d)."""
    # Compute all pairs of vertices at distance k!
    # Vertices:
    # u = 0, v = s
    # central path: 0, 1, ..., s (length s+1)
    # leg a: distances 1..a from u
    # leg b: distances 1..b from u
    # leg c: distances 1..c from v
    # leg d: distances 1..d from v
    # Let's build distance matrix explicitly (fast for n <= 40)
    n = a + b + c + d + s + 1
    adj = [[] for _ in range(n)]
    # central path 0..s
    for i in range(s):
        adj[i].append(i+1); adj[i+1].append(i)
    nxt = s + 1
    for root, L in [(0, a), (0, b), (s, c), (s, d)]:
        prev = root
        for _ in range(L):
            adj[prev].append(nxt); adj[nxt].append(prev)
            prev = nxt
            nxt += 1
    # BFS from each vertex to count pairs at distance k (or all k at once!)
    counts = [0] * n
    for src in range(n):
        dist = [-1] * n
        dist[src] = 0
        q = [src]
        for x in q:
            for y in adj[x]:
                if dist[y] == -1:
                    dist[y] = dist[x] + 1
                    counts[dist[y]] += 1
                    q.append(y)
    return tuple(c // 2 for c in counts[1:])

# Check if path vector alone distinguishes all H-trees up to n=24!
for n in range(6, 25):
    e = n - 1
    htrees = set()
    for s in range(1, e - 3):
        rem = e - s
        for a in range(1, rem - 2):
            for b in range(a, rem - 1 - a):
                for c in range(1, rem - a - b):
                    d = rem - a - b - c
                    if d >= c:
                        htrees.add(htree_canonical(a, b, s, c, d))
    by_paths = defaultdict(list)
    for h in htrees:
        pv = count_paths_htree(*h, 0)
        by_paths[pv].append(h)
    colls = [g for g in by_paths.values() if len(g) > 1]
    if colls or n in (10, 15, 20, 24):
        print(f"n={n:2d}: #H-trees={len(htrees):4d}, path-vector collisions={len(colls)}")
        for g in colls[:5]:
            print("   collision:", g)
