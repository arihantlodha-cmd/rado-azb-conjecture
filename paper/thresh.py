"""Exact per-(a,b,D) check of the hand argument for 9a <= D <= M-1 (Theorem large).
Middle counting: windows s = min(D, L+1-D); |A_c'| <= |C|+1 <= 2a+1; |A_c| <= b*ceil(ceil(s/b)/p), p >= lam-2.
Near pigeonhole (needs p >= lam-1): exclude c' at 6 positions via owners."""
import sys
from math import gcd, ceil
def ok_middle(a, b, D):
    M = a*a + a + 1; L = M + 2*b; K = D - 1; lam = (K - 1)//a + 1
    if lam < 5: return False
    p = lam - 2; s = min(D, L + 1 - D)
    return s > 2*(b*ceil(ceil(s/b)/p) + 2*a + 1)
def ok_near(a, b, D):
    M = a*a + a + 1; K = D - 1; lam = (K - 1)//a + 1
    u1 = pow(b, -1, a); j1 = (b*u1 - 1)//a
    if lam < 5 or a//b + 1 > lam - 3 or b*(a + 1) > K: return False
    p = lam - 1                      # Lemma S+
    if p < 3: return False
    free = a - (p - 1); F = 2*free
    # bottom positions 0,b,2b: m in [2, F+5]
    mtop = F + 5
    if j1 + b*mtop > K - a or u1 + a*mtop > K: return False
    # top positions D+kb, k=0,1,2
    for k in range(3):
        mlo = k + -(-(a + 1)//b); mhi = (K - u1)//a
        avail = mhi - mlo + 1
        mult = 0
        if (D - j1) % b == 0:
            dd = (D - j1)//b       # delta_m = b*(dd - (m-k)); bad if 1 <= dd-(m-k) <= p-1
            mult = sum(1 for m in range(mlo, mhi + 1) if 1 <= dd - (m - k) <= a - 1)   # d < p <= a
        if D - j1 - b*(mhi - k) < 1: return False   # all distances positive
        if avail - mult - F - 2 < 1: return False
    return True
LOW = float(sys.argv[2]) if len(sys.argv) > 2 and __name__ == '__main__' else 9.0
def check(a, b):
    M = a*a + a + 1
    bad = [D for D in range(int(LOW*a), M) if not (ok_middle(a, b, D) or ok_near(a, b, D))]
    return bad
if __name__ == "__main__":
    amax = int(sys.argv[1])
    worst = 0
    for a in range(17, amax + 1):
        for b in range(2, a):
            if gcd(a, b) == 1 and b*b + a*b < a*a + a + b:
                bad = check(a, b)
                if bad: worst = a; print(f"a={a} b={b}: {len(bad)} D values fail, e.g. {bad[:3]} (M-D={a*a+a+1-bad[0]})", flush=True)
    print("largest failing a:", worst)
    