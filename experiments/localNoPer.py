"""W=2 local instance, additionally forbidding any window of lam consecutive f-positions that is constant or 2-periodic.
If the max length drops far below D+2a, long configurations must contain such a stretch."""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def sat(a, b, D, T, lam, W=2):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    S = Cadical153(); top = 6*T + 10
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1):
        S.add_clause([F(j,0), F(j,1), F(j,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
    for w in range(1, W+1):
        for v in range(1, T - a*w + 1):
            tr = sorted({b*w, v, v + a*w})
            for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(T+1):
        for j in range(i+1, T+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    # e_j <-> f(j) = f(j+2)   (2-periodic window = all e_j true on it; constant window is also 2-periodic)
    E = lambda j: top + j + 1
    for j in range(T - 1):
        for k in range(3): S.add_clause([-F(j,k), -F(j+2,k), E(j)])
        for k in range(3): S.add_clause([-E(j), -F(j,k), F(j+2,k)])
    for s in range(0, T + 2 - lam):
        S.add_clause([-E(j) for j in range(s, s + lam - 2)])
    r = S.solve()
    if r and MODEL is not None:
        m = set(S.get_model()); MODEL['psi'] = ''.join(str(next(k for k in range(3) if P(u,k) in m)) for u in range(1, T+1)); MODEL['f'] = ''.join(str(next(k for k in range(3) if F(j,k) in m)) for j in range(T+1))
    S.delete(); return r
MODEL = None
def maxT(a, b, D, lam, hi):
    if sat(a, b, D, hi, lam): return hi
    lo = D
    while lo < hi:
        mid = (lo + hi + 1)//2
        if sat(a, b, D, mid, lam): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == '__main__':
 a, b = map(int, sys.argv[1:3]); lam = int(sys.argv[3])
 for D in map(int, sys.argv[4:]):
    t = maxT(a, b, D, lam, 12*a)
    print(f"a={a} b={b} D={D} lam={lam}: max positions {t+1}{'(cap)' if t >= 12*a else ''}  [D+2a+max(8,b+2) = {D+2*a+max(8,b+2)}]", flush=True)
