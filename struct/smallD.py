"""Small-D theorem bookkeeping.  For 3<=D<=46 the window lemma (winlight.py, SAT) gives: in every window [s,s+T0] of [0,M]
one of the colours 0,1 occurs at most twice in [s+m, s+T0-m].  With I0 = T0-2m+1 this gives a global light colour l and
n = |A_l cap [0,M]| <= 2*ceil((M+1-2m)/I0) + 2m.  Lemma stretch: consecutive l-points are <= beta+1 apart, so three consecutive
ones have r-p <= 2beta+2, and Lemma three points (d=D, T=M) needs M+1 <= 3D + 9n + (r-p).  This script finds, for each D, the
least a0 such that the inequality fails for every a in [a0, AMAX] (and checks the analytic tail)."""
import math
def params(D):
    if D == 3: return 44, 4
    if D <= 13: return 44, 2
    return 3*D + 4, 2
def beta(a, D):
    return 2*D + a if D >= 2*a + 4 else max(3*D - 2, 2*D + 2*a + 2)
def fails(a, D):                      # True = contradiction reached (inequality fails)
    M = a*a + a + 1; T0, m = params(D); I0 = T0 - 2*m + 1
    if T0 > M or I0 <= D + 9 or M + 1 < 3*(beta(a, D) + 1): return False
    nmax = 2*math.ceil((M + 1 - 2*m)/I0) + 2*m
    best = max(3*D + 9*n + min(2*beta(a, D) + 2, (2*M)//(n - 2)) for n in range(3, nmax + 1))
    return M + 1 > best
AMAX = 400
worst = 0
for D in range(3, 47):
    T0, m = params(D); I0 = T0 - 2*m + 1
    ok = [a for a in range(4, AMAX + 1) if fails(a, D)]
    a0 = next(a for a in range(AMAX, 3, -1) if not fails(a, D)) + 1 if not all(fails(a, D) for a in range(4, AMAX+1)) else 4
    worst = max(worst, a0)
    print(f"D={D:2d} T0={T0:3d} m={m} I0={I0:3d}: contradiction for all {a0} <= a <= {AMAX}")
print("worst a0 =", worst)
# analytic tail: n <= 2(M+1-2m)/I0 + 2 + 2m, 2beta+2 = 4D+4a+6 (D <= 46 < 2a+4 for a >= 22), so it suffices that
# (M+1)(1 - 18/I0) > 3D + 18 + 18m + 4D + 4a + 6; with I0 >= 37, m <= 4, D <= 46 this is 0.5135(a^2+a+2) > 4a + 418.
a = 22
while not (0.5135*(a*a + a + 2) > 4*a + 418): a += 1
print("analytic bound valid for all a >=", a, "(I0 >= 37, m <= 4, D <= 46)")
