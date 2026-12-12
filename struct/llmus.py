"""Distances needed to refute: |A_0 ∩ [m,T-m]| >= 3 and |A_1 ∩ [m,T-m]| >= 3. Usage: llmus.py D T m"""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
D, T, m = map(int, sys.argv[1:4])
P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1; Sel = lambda u: 6*T + 10 + u
S = Cadical153(); top = 8*T + 20
for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
for j in range(T+1):
    S.add_clause([F(j,0), F(j,1), F(j,2)])
    for k in range(3):
        for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
for i in range(T+1):
    for j in range(i+1, T+1):
        for k in range(3): S.add_clause([-Sel(j-i), -F(i,k), -F(j,k), -P(j-i,k)])
for u in range(1, D): S.add_clause([-P(u,2)])
S.add_clause([P(D,2)])
for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
for c in (0, 1):
    enc = CardEnc.atleast(lits=[F(j,c) for j in range(m, T-m+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
    top = max(top, enc.nv)
    for cl in enc.clauses: S.add_clause(cl)
keep = set(range(1, T+1))
assert not S.solve(assumptions=[Sel(u) for u in keep]), "SAT"
keep = {x - 6*T - 10 for x in S.get_core()}
for u in sorted(keep, reverse=True):
    if u not in keep: continue
    if not S.solve(assumptions=[Sel(x) for x in keep - {u}]):
        keep = {x - 6*T - 10 for x in S.get_core()}
print(f"D={D} T={T} m={m}: {len(keep)} distances: {sorted(keep)}", flush=True)
