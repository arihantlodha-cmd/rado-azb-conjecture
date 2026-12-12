# Exact coverage check for Theorem (three-point range): for every a in [lo,hi] and D in [47, 4.5a),
# M+1 > 3D + 9n + min(2*beta+2, floor(2M/(n-2)))  for every 3 <= n <= mu(D)*ceil((M+1)/D).
import math, sys
import numpy as np
def beta(a, D): return 2*D + a if D >= 2*a + 4 else max(3*D - 2, 2*D + 2*a + 2)
def mu(D):
    return max(k for k in range(0, D + 1) if k * max(k, math.ceil(D / 2) - k) <= 2*D - 1)
lo, hi = int(sys.argv[1]), int(sys.argv[2])
fails = []; fast = slow = 0
for a in range(lo, hi + 1):
    M = a*a + a + 1
    for D in range(47, math.ceil(4.5*a)):
        C = 2*beta(a, D) + 2
        nmax = mu(D) * math.ceil((M + 1) / D)
        if M + 1 > 3*D + 9*nmax + C: fast += 1; continue
        slow += 1
        n = np.arange(3, nmax + 1, dtype=np.int64)
        rhs = 3*D + 9*n + np.minimum(C, (2*M) // (n - 2))
        if not (M + 1 > rhs).all(): fails.append((a, D))
print(f"a in [{lo},{hi}], D in [47,4.5a): fast {fast}, exact {slow}, failures {fails[:10]} ({len(fails)})")
print("mu:", {D: mu(D) for D in (36, 47, 48, 49, 100, 1000)})
