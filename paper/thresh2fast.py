"""Fast conservative version of thresh2 (product bound + Lemma S): g is bounded above in O(1) using convexity of
x + c/x (continuous upper bound, so the check stays sound)."""
import sys
from math import gcd, ceil
from thresh import ok_near
def g_upper(a, b, s, p):
    alpha = 2*a + 1; beta = b*ceil(ceil(s/b)/p); c = 2*s - 1
    xs = min(alpha, c // beta)                    # x <= xs: min(beta, c//x) = beta
    best = xs + beta if xs >= 1 else 0
    if xs < alpha:
        x1 = max(xs + 1, 1)
        best = max(best, x1 + c / x1, alpha + c / alpha)
    return best
def ok_mid(a, b, D):
    M = a*a + a + 1; L = M + 2*b; K = D - 1; lam = (K - 1)//a + 1
    if lam < 5: return False
    s = min(D, L + 1 - D)
    return s > 2*g_upper(a, b, s, lam - 2)
amin, amax, low = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
fails = []
for a in range(amin, amax + 1):
    M = a*a + a + 1
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b:
            for D in range(int(low*a), M):
                if not (ok_mid(a, b, D) or (D > M - 12*a and ok_near(a, b, D))):
                    fails.append((a, b, D)); print("FAIL", a, b, D, flush=True); break
    if a % 20 == 0: print("done through a =", a, flush=True)
print("failures:", len(fails))
