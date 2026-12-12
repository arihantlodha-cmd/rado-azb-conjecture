"""LL threshold when (P) is imposed only for distances <= Lmax. Usage: llrange.py D Lmax..."""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def bad(D, T, Lmax, m=2):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    S = Cadical153(); top = 6*T + 10
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1):
        S.add_clause([F(j,0), F(j,1), F(j,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
    for i in range(T+1):
        for j in range(i+1, min(T, i+Lmax)+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    for c in (0, 1):
        enc = CardEnc.atleast(lits=[F(j,c) for j in range(m, T-m+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for cl in enc.clauses: S.add_clause(cl)
    r = S.solve(); S.delete(); return r
D = int(sys.argv[1])
for Lmax in map(int, sys.argv[2:]):
    sats = [T for T in range(3*D, 6*D + 1) if bad(D, T, Lmax)]
    big = [T for T in sats if T > 3*D + 3]
    print(f"D={D} (P) only for distances <= {Lmax}: SAT beyond 3D+3 at {big[:5]}{'...' if len(big) > 5 else ''}", flush=True)
