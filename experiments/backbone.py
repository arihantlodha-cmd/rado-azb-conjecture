"""Backbone of the local problem (psi on [1,T], f on [0,T], psi 2-coloured on [1,D-1] with psi(1)=0, psi(D)=2)."""
import sys
from pysat.solvers import Cadical153
from rado import triples
def build(a, b, D, T):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    S = Cadical153()
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1): S.add_clause([F(j,0), F(j,1), F(j,2)])
    for tr in triples(a, b, T):
        for k in range(3): S.add_clause([-P(t,k) for t in tr])
    for i in range(T+1):
        for j in range(i+1, T+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)]); S.add_clause([P(1,0)])
    S.add_clause([P(u,1) for u in range(1, D)])
    return S, P, F
a, b, D, T = map(int, sys.argv[1:5])
S, P, F = build(a, b, D, T)
assert S.solve(), "UNSAT"
forced = {}
for u in range(1, T+1):
    opts = [k for k in range(3) if S.solve(assumptions=[P(u,k)])]
    forced[u] = opts
print(f"a={a} b={b} D={D} T={T}: possible psi colours per distance (colour 0 = psi(1), 2 = third)")
line = []
for u in range(1, T+1):
    o = forced[u]; line.append("".join(map(str,o)) if len(o) < 3 else "*")
for i in range(0, T, 20): print(f"{i+1:4d}: " + " ".join(f"{x:>3}" for x in line[i:i+20]))
print("multiples of b:", {b*w: forced[b*w] for w in range(1, T//b + 1) if b*w <= T and len(forced[b*w]) < 3})
