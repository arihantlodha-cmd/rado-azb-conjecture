"""Like thresh.py, but the middle argument also uses the sum-set bound |X||Y| <= 2s-1
(X = A_c' in a window, Y = A_c in a window; X-X and Y-Y meet only in 0, so x+y determines (x,y))."""
import sys
from math import gcd, ceil
from thresh import ok_near
def g_bound(a, b, s, p):
    alpha = 2*a + 1                       # |X| <= |C|+1 <= 2a+1
    beta = b*ceil(ceil(s/b)/p)            # |Y| <= b*ceil(ceil(s/b)/p)
    return max(x + min(beta, (2*s - 1)//x) for x in range(1, alpha + 1))
def ok_middle2(a, b, D):
    M = a*a + a + 1; L = M + 2*b; K = D - 1; lam = (K - 1)//a + 1
    if lam < 5: return False
    s = min(D, L + 1 - D)
    return s > 2*g_bound(a, b, s, lam - 2)
if __name__ == "__main__":
    amin, amax, low = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    worst = []
    for a in range(amin, amax + 1):
        for b in range(2, a):
            if gcd(a, b) == 1 and b*b + a*b < a*a + a + b:
                M = a*a + a + 1
                bad = [D for D in range(int(low*a), M) if not (ok_middle2(a, b, D) or ok_near(a, b, D))]
                if bad: worst.append(a); print(f"a={a} b={b}: {len(bad)} fail, first D={bad[0]} ({bad[0]/a:.2f}a), last D={bad[-1]} (M-D={M-bad[-1]})", flush=True)
    print("largest failing a:", max(worst) if worst else None)
