import numpy as np
import sympy as sp

# Check ALL 2-pair stalls on 12x4 Base #0 (0,0,0,6) — classify them up to symmetry,
# and test whether EVERY SINGLE ONE is actually SOS-reducible (rank < N)!

def analyze_base(mult):
    rows = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]]
    for c in range(4):
        for _ in range(mult[c]):
            rows.append([c])
    m, n = 12, 4
    sing = [r*4+c for r, cs in enumerate(rows) for c in cs]
    sing_set = set(sing)
    free = [a for a in range(48) if a not in sing_set]

    def unary_ok(a, b):
        r, c = divmod(a, 4)
        s, d = divmod(b, 4)
        if r == s: return False # e_in(1)=0!
        if r != s and c != d:
            if (r*4+d) in sing_set and (s*4+c) in sing_set: return False
        for t in range(m):
            if t == r or t == s: continue
            if (t*4+c) not in sing_set or (t*4+d) not in sing_set: continue
            for e in range(4):
                if e == c or e == d: continue
                if (t*4+e) in sing_set and (r*4+e) in sing_set and (s*4+e) in sing_set:
                    return False
        return True

    cands = [(free[i], free[j]) for i in range(len(free)) for j in range(i+1, len(free)) if unary_ok(free[i], free[j])]

    # Find ALL 2-pair stalls (where neither pair resolves on round 1 with holes everywhere else)
    # Wait: P1={a,b}, P2={c,d} stalls iff neither is col-deg, not complementary,
    # and P1's companions are {1 in F, 1 in P2} AND P2's companions are {1 in F, 1 in P1}!
    stalls = []
    case1 = 0 # 3x2 strip (2 cols, 3 rows)
    case2 = 0 # 2x3 strip (2 rows, 3 cols)
    other = 0
    case2_examples = []
    for i in range(len(cands)):
        a, b = cands[i]
        r1, c1 = divmod(a, 4); r2, c2 = divmod(b, 4)
        if c1 == c2: continue
        comp1 = {r1*4+c2, r2*4+c1}
        for j in range(i+1, len(cands)):
            x, y = cands[j]
            if x in (a, b) or y in (a, b): continue
            r3, c3 = divmod(x, 4); r4, c4 = divmod(y, 4)
            if c3 == c4: continue
            comp2 = {r3*4+c4, r4*4+c3}
            if comp1 == {x, y}: continue # complementary -> resolves!
            # Check if comp1 subset F U {x, y} and comp2 subset F U {a, b}
            occ = sing_set | {a, b, x, y}
            if comp1.issubset(occ) and comp2.issubset(occ):
                stalls.append((cands[i], cands[j]))
                rs = {r1, r2, r3, r4}
                cs = {c1, c2, c3, c4}
                if len(rs) == 3 and len(cs) == 2:
                    case1 += 1
                elif len(rs) == 2 and len(cs) == 3:
                    case2 += 1
                    if len(case2_examples) < 5:
                        case2_examples.append((cands[i], cands[j], sorted(rs), sorted(cs), [rows[r] for r in sorted(rs)]))
                else:
                    other += 1
    print(f"Base {mult}: stalls={len(stalls)} => case1(3x2)={case1}, case2(2x3)={case2}, other={other}")
    for ex in case2_examples[:3]:
        print("  Case 2 ex:", ex)

analyze_base((0,0,0,6))
analyze_base((1,1,2,2))

# Now examine Case 2 (2x3 strip) algebraically!
# Suppose rows r1, r2 and cols c1, c2, c3 have:
#   (r1, c1) in P1, (r1, c2) in F, (r1, c3) in P2
#   (r2, c1) in P2, (r2, c2) in P1, (r2, c3) in F
# Notice on ANY maximum 4-column base, there are 6 pair rows covering ALL 6 column pairs:
# In particular, there are 3 pair-rows covering {c1, c2}, {c1, c3}, {c2, c3}!
# Wait: AT LEAST ONE of {c1, c2}, {c1, c3}, {c2, c3} is a pair-row OUTSIDE {r1, r2}!
# Let's test if adding JUST ONE pair-row (say row r3 with F={c1, c2} or {c1, c3} or {c2, c3}) makes Case 2 reducible!
def test_rank_dr(m, n, singletons, pairs, max_iter=3000):
    occ = sorted(set(singletons) | {x for p in pairs for x in p})
    idx = {a: i for i, a in enumerate(occ)}
    K = len(occ)
    N = len(singletons) + len(pairs)
    B0 = np.zeros((N, K))
    k = 0
    for a in singletons: B0[k, idx[a]] = 1.0; k += 1
    for a, b in pairs: B0[k, idx[a]] = 1.0; B0[k, idx[b]] = 1.0; k += 1
    G0 = B0.T @ B0
    free_rects = []
    for r1 in range(m):
        for r2 in range(r1+1, m):
            for c1 in range(n):
                for c2 in range(c1+1, n):
                    p, q = r1*n+c1, r2*n+c2
                    u, v = r1*n+c2, r2*n+c1
                    if p in idx and q in idx and u in idx and v in idx:
                        free_rects.append((idx[p], idx[q], idx[u], idx[v]))
    def proj_aff(M):
        res = G0.copy()
        for ip, iq, iu, iv in free_rects:
            t = 0.5 * ((M[ip, iq] - G0[ip, iq]) - (M[iu, iv] - G0[iu, iv]))
            res[ip, iq] = res[iq, ip] = G0[ip, iq] + t
            res[iu, iv] = res[iv, iu] = G0[iu, iv] - t
        return res
    def proj_rank(M):
        vals, vecs = np.linalg.eigh(M)
        vn = np.zeros_like(vals)
        vn[-(N-1):] = np.maximum(vals[-(N-1):], 0.0)
        return (vecs * vn) @ vecs.T

    rng = np.random.default_rng(7)
    for trial in range(5):
        t0 = rng.normal(0, 0.2, size=len(free_rects))
        X = G0.copy()
        for k2, (ip, iq, iu, iv) in enumerate(free_rects):
            X[ip, iq] = X[iq, ip] = G0[ip, iq] + t0[k2]
            X[iu, iv] = X[iv, iu] = G0[iu, iv] - t0[k2]
        # Douglas-Rachford!
        for it in range(max_iter):
            Y = proj_rank(X)
            Z = proj_aff(2*Y - X)
            X = X + Z - Y
            if it % 50 == 0:
                err = np.linalg.norm(Z - Y, 'fro')
                if err < 1e-12:
                    return True, err, Z
        err = np.linalg.norm(proj_aff(proj_rank(X)) - proj_rank(X), 'fro')
        if err < 1e-9:
            return True, err, proj_aff(proj_rank(X))
    return False, err, None

print("\nTesting minimal Case 2 subdisplays (rows 0,1 = Case 2 on cols 0,1,2):")
# Row 0: (0,0)=P1, (0,1)=F, (0,2)=P2
# Row 1: (1,0)=P2, (1,1)=P1, (1,2)=F
for name, extra_rows in [
    ("Just 2x3 (N=4)", []),
    ("+ row2={0,1} (N=6)", [[0,1]]),
    ("+ row2={0,2} (N=6)", [[0,2]]),
    ("+ row2={1,2} (N=6)", [[1,2]]),
    ("+ row2={0,1}, row3={0,2} (N=8)", [[0,1], [0,2]]),
    ("+ row2={0,1}, row3={0,2}, row4={1,2} (N=10)", [[0,1], [0,2], [1,2]]),
]:
    m = 2 + len(extra_rows)
    sing = [0*3+1, 1*3+2]
    for ri, cs in enumerate(extra_rows):
        for c in cs: sing.append((2+ri)*3 + c)
    pairs = [(0*3+0, 1*3+1), (1*3+0, 0*3+2)]
    red, err, G = test_rank_dr(m, 3, sing, pairs)
    print(f"  {name}: reducible={red}, err={err:.2e}")
