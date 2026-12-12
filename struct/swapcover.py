# Coverage of the "swap" argument: contradiction if M+1 > 3D + 9 n_l + delta3,
# n_l <= m_l * ceil((M+1)/D) (product lemma), delta3 <= min(2beta+2, 2M/(n-2)).
import math
def beta(a, D): return 2*D + a if D >= 2*a + 4 else max(3*D - 2, 2*D + 2*a + 2)
def mlight(D):
    # largest k allowed: exists m_h >= max(k, D/2 - k) with k*m_h <= 2D-1
    best = 0
    for k in range(0, D + 1):
        mh = max(k, math.ceil(D/2 - k))
        if k * mh <= 2*D - 1: best = k
    return best
def covered(a, D):
    M = a*a + a + 1; b = beta(a, D); ml = mlight(D)
    nmax = ml * math.ceil((M + 1) / D)
    for n in range(3, nmax + 1):
        d3 = min(2*b + 2, (2*M) // max(n - 2, 1))
        if M + 1 <= 3*D + 9*n + d3: return False, n
    return True, None
for a in [65, 70, 80, 100, 150, 200, 400]:
    bad = [D for D in range(3, math.ceil(4.5*a)) if not covered(a, D)[0]]
    print(a, "uncovered D:", (min(bad), max(bad), len(bad)) if bad else "none")
print({D: mlight(D) for D in [30, 36, 40, 45, 46, 48, 49, 60, 100]})

if __name__ == "__main__":
    import sys
    lo, hi = 65, 3000; worst = 0; fails = []
    for a in range(lo, hi + 1):
        for D in range(47, math.ceil(4.5*a)):
            if not covered(a, D)[0]: fails.append((a, D))
    print("all a in [65,3000], D in [47,4.5a):", "covered" if not fails else fails[:20])
    for D0 in range(40, 47):
        print(D0, "first a from which D>=D0 covered:", next((a for a in range(20, 400) if all(covered(a, D)[0] for D in range(D0, math.ceil(4.5*a)))), None))
