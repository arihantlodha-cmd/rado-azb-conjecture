"""thresh2 + clique bound: a set in a window of length s whose differences lie in ONE psi-class (a good set)
has n(n-1) <= (s-1)(a+b). Applies to X = A_c' cap I and Y = A_c cap I for s <= D, for every lambda."""
import sys
from math import gcd, ceil, isqrt
from thresh import ok_near
def cliq(a, b, s):
    n = isqrt((s - 1)*(a + b)) + 2
    while n*(n - 1) > (s - 1)*(a + b): n -= 1
    return n
def g_bound(a, b, s, lam):
    q = cliq(a, b, s)
    alpha = min(2*a + 1, q) if lam >= 5 else q
    beta = min(b*ceil(ceil(s/b)/(lam - 2)), q) if lam >= 5 else q
    return max(x + min(beta, (2*s - 1)//x) for x in range(1, alpha + 1))
def ok_middle3(a, b, D):
    M = a*a + a + 1; L = M + 2*b; K = D - 1; lam = (K - 1)//a + 1
    s = min(D, L + 1 - D)
    return s > 2*g_bound(a, b, s, lam)
if __name__ == "__main__":
    amin, amax, low = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
    worst = []
    for a in range(amin, amax + 1):
        for b in range(2, a):
            if gcd(a, b) == 1 and b*b + a*b < a*a + a + b:
                M = a*a + a + 1
                bad = [D for D in range(max(3, int(low*a)), M) if not (ok_middle3(a, b, D) or ok_near(a, b, D))]
                if bad: worst.append(a); print(f"a={a} b={b}: {len(bad)} fail, D in [{bad[0]} ({bad[0]/a:.2f}a), {bad[-1]}]", flush=True)
    print("largest failing a:", max(worst) if worst else None)
