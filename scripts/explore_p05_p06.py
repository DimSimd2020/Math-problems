import math
from collections import Counter

def partitions(n, max_val=None):
    if max_val is None:
        max_val = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_val), 0, -1):
        for rest in partitions(n - first, first):
            yield (first,) + rest

def hook_dim(lam):
    n = sum(lam)
    conj = []
    if lam:
        for j in range(lam[0]):
            conj.append(sum(1 for row in lam if row > j))
    prod = 1
    for i, row in enumerate(lam):
        for j in range(row):
            h = (row - j) + (conj[j] - i) - 1
            prod *= h
    return math.factorial(n) // prod

def vp(x, p):
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c

def is_hook(lam):
    return len(lam) <= 1 or lam[1] == 1

def primes_up_to(n):
    res = []
    for x in range(2, n + 1):
        if all(x % d != 0 for d in range(2, int(x**0.5) + 1)):
            res.append(x)
    return res

for n in [4, 5, 6, 7, 8, 9, 10, 12]:
    parts = list(partitions(n))
    print(f"=== n = {n} (#partitions = {len(parts)}) ===")
    for p in primes_up_to(n):
        surv = [(lam, hook_dim(lam), hook_dim(lam) % p) for lam in parts if hook_dim(lam) % p != 0]
        hooks_in_surv = sum(1 for lam, _, _ in surv if is_hook(lam))
        print(f"  p={p:2d}: {len(surv):2d} irreps with p !| f^lam (hooks: {hooks_in_surv}):")
        if len(surv) <= 14:
            print("    ", [(lam, d % p) for lam, d, _ in surv])
        else:
            print("    ", [(lam, d % p) for lam, d, _ in surv[:8]], "...")
