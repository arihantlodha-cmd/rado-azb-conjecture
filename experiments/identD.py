"""Max line length WITH identification (I) for fixed D: psi on [1,M] good, psi 2-col on [1,D-1], psi(D)=third;
f on [0,Lx] with (P) (distances <= M) and (I)."""
import sys
from pysat.solvers import Cadical153
from rado import triples
def sat(a, b, D, Lx):
    M = a*a + a + 1
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*M + 3*j + k + 1
    S = Cadical153()
    for u in range(1, M+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(Lx+1): S.add_clause([F(j,0), F(j,1), F(j,2)])
    for tr in triples(a, b, M):
        for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(Lx+1):
        for j in range(i+1, min(Lx, i+M)+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for j in range(Lx+1):
        t = 1 + a*j
        if t % b == 0 and t//b <= M:
            for k in range(3): S.add_clause([-F(j,k), P(t//b,k)]); S.add_clause([F(j,k), -P(t//b,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)]); S.add_clause([P(1,0)]); S.add_clause([P(u,1) for u in range(1, D)])
    r = S.solve(); S.delete(); return r
a, b = int(sys.argv[1]), int(sys.argv[2])
for D in map(int, sys.argv[3:]):
    lo, hi = 0, a*a + a + 2*b
    while lo < hi:
        mid = (lo + hi + 1)//2
        if sat(a, b, D, mid): lo = mid
        else: hi = mid - 1
    print(f"a={a} b={b} D={D}: max line positions with (I) = {lo+1} (= {(lo+1)/a:.2f}a; D+2b+1 = {D+2*b+1})", flush=True)
