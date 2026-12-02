import sympy as sp

# Verify exact 6-to-5 SOS identity for Case 1 (3x2 strip + 4th pair-row)!
A, B, C, D, u, v = sp.symbols('A B C D u v', real=True)
P6 = (A*u + B*v)**2 + (B*u + C*v)**2 + (A*v)**2 + (C*u)**2 + (D*u)**2 + (D*v)**2

S = (A + C) / sp.sqrt(2)
T = (A - C) / sp.sqrt(2)
x = S + B
y = S - B
p = u + v
q = u - v
cp = (2 + sp.sqrt(2)) / 8
cm = (2 - sp.sqrt(2)) / 8

f1 = sp.sqrt(cm) * (x*q + y*p)
f2 = sp.sqrt(cp) * x*p - (cm / sp.sqrt(cp)) * y*q
f3 = sp.sqrt(cp - cm**2 / cp) * y*q
f4 = T*u + D*v
f5 = T*v - D*u

diff = sp.simplify(sp.expand(P6 - (f1**2 + f2**2 + f3**2 + f4**2 + f5**2)))
print("Exact 6-to-5 Case 1 identity difference:", diff)
assert diff == 0

# WAIT! Can we even simplify the coefficients to Q(sqrt(2)) or RATIONAL weights?!
# Notice cp = (2+sqrt(2))/8, cm = (2-sqrt(2))/8.
# Try rationalizing! Wait: cp/cm = (2+sqrt(2))/(2-sqrt(2)) = (2+sqrt(2))^2/2 = 3 + 2*sqrt(2).
# Even better: what about Case 1 with ONLY 3 rows (no D)? Check if P4 = (Au+Bv)^2 + (Bu+Cv)^2 + (Av)^2 + (Cu)^2
# is reducible or irreducible!
# Wait: P4 = (S^2+B^2)(u^2+v^2) + 2*sqrt(2)*B*S*u*v + T^2*(u^2+v^2).
# Since T^2*(u^2+v^2) = (Tu)^2 + (Tv)^2 has rank 2, 3 + 2 = 5 > 4!
# Wait: does P4 itself have rank 3 or 4?
# Notice on 3x2, EVERY biquadratic form has rank <= 4, and for generic 3x2 can be 4 (e.g. z2(3,2)=4!).
# Wait: let's check if P4 + (D*u)^2 (ONLY ONE extra singleton!) or P4 + (A*w)^2 + ... reduces!
# Let's check P4 rank directly via SDP / numerical Gram check!
import numpy as np
from scipy.optimize import minimize

def check_rank_biquad(m, n, singletons, pairs, trials=5):
    """Test whether P_{F,D} has a PSD Gram matrix of rank <= N-1."""
    # Monomials of degree (1,1): MN = m*n
    MN = m * n
    N = len(singletons) + len(pairs)
    # Build target biquadratic polynomial coefficients in (r1<=r2, c1<=c2)
    # Gram matrix G of size MN x MN:
    # Diagonal entries G[a,a] = 1 if a in occ else 0
    # Same row / col entries G[a,b] = delta(a,b)
    # Genuine rectangles (r1<r2, c1<c2): G[p,q] + G[u,v] = delta(p,q) + delta(u,v)
    occ = set(singletons)
    delta = {}
    for a, b in pairs:
        occ.add(a); occ.add(b)
        delta[(min(a,b), max(a,b))] = 1
    occ_list = sorted(occ)
    idx = {a: i for i, a in enumerate(occ_list)}
    K = len(occ_list)
    # Displayed Gram matrix G0 (rank N):
    B0 = np.zeros((N, K))
    row_i = 0
    for a in singletons:
        B0[row_i, idx[a]] = 1.0; row_i += 1
    for a, b in pairs:
        B0[row_i, idx[a]] = 1.0; B0[row_i, idx[b]] = 1.0; row_i += 1
    G0 = B0.T @ B0

    # Affine subspace of perturbations H (symmetric KxK) with:
    # H[i,i] = 0
    # H[i,j] = 0 if same row or same col
    # H[p,q] + H[u,v] = 0 for genuine rectangles with all 4 corners occupied
    # H[p,q] = 0 if opposite diagonal has a hole
    # Build basis of valid perturbations H:
    free_rects = []
    for r1 in range(m):
        for r2 in range(r1+1, m):
            for c1 in range(n):
                for c2 in range(c1+1, n):
                    p, q = r1*n+c1, r2*n+c2
                    u, v = r1*n+c2, r2*n+c1
                    if p in idx and q in idx and u in idx and v in idx:
                        free_rects.append((idx[p], idx[q], idx[u], idx[v]))
    # Each free rectangle gives 1 free parameter t: H[p,q] += t, H[u,v] -= t!
    # Wait: every pair {i, j} of cells in distinct rows and distinct columns uniquely determines a rectangle!
    # So the free parameters are literally 1 per all-occupied genuine rectangle!
    d = len(free_rects)
    if d == 0:
        return N, 0.0, None
    # Try to minimize smallest eigenvalue of G0 + H(t) is wrong -- we want G0 + H(t) >= 0 with rank <= N-1!
    # Equivalent: minimize nuclear norm / log-det / smallest N-th largest eigenvalue, or alternate projections onto:
    #   S1 = {G0 + H(t)} (exact affine projection!)
    #   S2 = {PSD matrices of rank <= N-1} (exact eigendecomposition truncation!)
    def proj_affine(M):
        # Project symmetric KxK matrix M onto {G0 + H(t)}:
        # On diagonal and same-line entries and hole-companion diagonals: equals G0!
        # On all-occupied rectangle diagonals {p,q} and {u,v}:
        # M'[p,q] = G0[p,q] + t, M'[u,v] = G0[u,v] - t, minimizing (M'[p,q]-M[p,q])^2 + (M'[u,v]-M[u,v])^2
        # => t = ((M[p,q] - G0[p,q]) - (M[u,v] - G0[u,v])) / 2
        res = G0.copy()
        for ip, iq, iu, iv in free_rects:
            t = 0.5 * ((M[ip, iq] - G0[ip, iq]) - (M[iu, iv] - G0[iu, iv]))
            res[ip, iq] = res[iq, ip] = G0[ip, iq] + t
            res[iu, iv] = res[iv, iu] = G0[iu, iv] - t
        return res

    rng = np.random.default_rng(42)
    best_err = 1e9
    best_G = None
    for tr in range(trials):
        # Random starting perturbation
        t0 = rng.normal(0, 0.3, size=d)
        G = G0.copy()
        for k, (ip, iq, iu, iv) in enumerate(free_rects):
            G[ip, iq] = G[iq, ip] = G0[ip, iq] + t0[k]
            G[iu, iv] = G[iv, iu] = G0[iu, iv] - t0[k]
        for it in range(800):
            vals, vecs = np.linalg.eigh(G)
            # Keep top N-1 positive eigenvalues
            vals_new = np.zeros_like(vals)
            vals_new[-(N-1):] = np.maximum(vals[-(N-1):], 0.0)
            G_low = (vecs * vals_new) @ vecs.T
            G_aff = proj_affine(G_low)
            err = np.linalg.norm(G_aff - G_low, 'fro')
            G = G_aff
            if err < 1e-11:
                return N - 1, err, G
        if err < best_err:
            best_err = err
            best_G = G
    return N, best_err, best_G

# Test P4 (3x2) vs P6 (4x2)!
r4, e4, _ = check_rank_biquad(3, 2, [1, 4], [(0, 3), (2, 5)], trials=10)
print(f"3x2 P4 (4 squares): rank={r4}, best_err={e4:.2e}")
r6, e6, _ = check_rank_biquad(4, 2, [1, 4, 6, 7], [(0, 3), (2, 5)], trials=10)
print(f"4x2 P6 (6 squares): rank={r6}, best_err={e6:.2e}")

# NOW TEST CASE 2 (2x3 strip) inside 12x4 Base #0 (0,0,0,6)!
# Pair rows: {0,1},{0,2},{0,3},{1,2},{1,3},{2,3}; 6 singleton rows {3}
rows = [[0,1],[0,2],[0,3],[1,2],[1,3],[2,3]] + [[3]]*6
sing = [r*4+c for r, cols in enumerate(rows) for c in cols]
# Wait: Case 2 is rows r1, r2 and cols c1, c2, c3:
# (r1,c1) in P1, (r1,c2) in F, (r1,c3) in P2
# (r2,c1) in P2, (r2,c2) in P1, (r2,c3) in F
# Find an actual Case 2 pair on Base #0!
# Take r1=0 (F={0,1}), r2=1 (F={0,2})? Wait: we need (r1,c2) in F, (r2,c3) in F, and (r1,c1),(r1,c3),(r2,c1),(r2,c2) all FREE!
# In r1=6 (F={3}), r2=0 (F={0,1}): r1 has free {0,1,2}, r2 has free {2,3}:
# Try c1=2, c2=3, c3=0: (r1=6, c2=3) in F! (r2=0, c3=0) in F!
# (r1, c1)=(6,2) free! (r1, c3)=(6,0) free! (r2, c1)=(0,2) free! (r2, c2)=(0,3) free!
# So P1={(6,2),(0,3)} = {26, 3}, P2={(0,2),(6,0)} = {2, 24}!
r_c2, e_c2, _ = check_rank_biquad(12, 4, sing, [(26, 3), (2, 24)], trials=10)
print(f"12x4 Case 2 (2x3 strip on full 12x4 base, N=20): rank={r_c2}, best_err={e_c2:.2e}")

# Also test Case 2 with JUST rows {0, 6} + ONE pair row? Wait: in 12x4 Base #0, rows 6..11 all have F={3}!
# Test Case 2 with rows {0, 1, 2, 3, 4, 5, 6}:
sing7 = [r*4+c for r in range(7) for c in rows[r]]
r_c2_7, e_c2_7, _ = check_rank_biquad(7, 4, sing7, [(26, 3), (2, 24)], trials=10)
print(f"7x4 Case 2 (6 pair-rows + 1 sing-row, N=15): rank={r_c2_7}, best_err={e_c2_7:.2e}")
