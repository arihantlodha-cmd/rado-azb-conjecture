"""Minimal set of distances needed to refute VD(w) on [0,3w-1]. Usage: vdmus.py D w [T]"""
import sys
from pysat.solvers import Cadical153
D, w = int(sys.argv[1]), int(sys.argv[2]); T = int(sys.argv[3]) if len(sys.argv) > 3 else 3*w - 1
P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1; Sel = lambda u: 6*T + 10 + u
S = Cadical153()
for u in range(1, T+1):
    S.add_clause([P(u,0), P(u,1), P(u,2)])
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
for s in range(0, T + 2 - w):
    for k in range(3): S.add_clause([F(j,k) for j in range(s, s+w)])
keep = set(range(1, T+1))
assert not S.solve(assumptions=[Sel(u) for u in keep]), "SAT"
core = S.get_core(); keep = {x - 6*T - 10 for x in core}
for u in sorted(keep, reverse=True):
    trial = keep - {u}
    if not S.solve(assumptions=[Sel(x) for x in trial]):
        keep = {x - 6*T - 10 for x in S.get_core()}
print(f"D={D} w={w} T={T}: {len(keep)} distances: {sorted(keep)}", flush=True)
