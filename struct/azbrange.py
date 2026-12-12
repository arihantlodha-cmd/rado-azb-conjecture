"""AZB local instance (G1+G2) with (P) only for distances u <= L: least T that is UNSAT (cap 4*T_full)."""
import sys, time
from pysat.solvers import Cadical153
def sat(a, b, D, T, L, G=(1, 2)):
    S = Cadical153()
    P = lambda u, k: 3*(u-1) + k + 1
    F = lambda j, k: 3*T + 3*j + k + 1
    for u in range(1, T+1):
        S.add_clause([P(u,0), P(u,1), P(u,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-P(u,k), -P(u,l)])
    for j in range(T+1):
        S.add_clause([F(j,0), F(j,1), F(j,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
    for w in G:
        if b*w > T: continue
        for v in range(1, T - a*w + 1):
            tr = sorted({b*w, v, v + a*w})
            for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(T+1):
        for j in range(i+1, min(T, i+L)+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    return S.solve()
def least(a, b, D, L, lo, cap):
    T = lo
    while T <= cap and sat(a, b, D, T, L): T += 1
    return T if T <= cap else None
if __name__ == "__main__":
    a, b, D = map(int, sys.argv[1:4])
    full = least(a, b, D, 10**6, D, 6*(D + 2*a))
    print(f"a={a} b={b} D={D}: least UNSAT T with all distances = {full}", flush=True)
    for L in map(int, sys.argv[4:]):
        t0 = time.time(); r = least(a, b, D, L, full, 4*full)
        print(f"  L={L}: least UNSAT T = {r}  {time.time()-t0:.0f}s", flush=True)
