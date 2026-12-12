"""Print an extremal local configuration (psi on [1,T], f on [0,T]) at the max T."""
import sys
from pysat.solvers import Cadical153
from rado import triples
from localD import maxT
def model(a, b, D, T):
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
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    assert S.solve(); m = set(S.get_model())
    psi = "".join(str(next(k for k in range(3) if P(u,k) in m)) for u in range(1, T+1))
    f = "".join(str(next(k for k in range(3) if F(j,k) in m)) for j in range(T+1))
    return psi, f
a, b, D = map(int, sys.argv[1:4])
T = maxT(a, b, D, D + 6*a)
psi, f = model(a, b, D, T)
print(f"a={a} b={b} D={D} maxT={T}")
print("psi(1..T):", " ".join(psi[i:i+10] for i in range(0, len(psi), 10)))
print("f(0..T):  ", " ".join(f[i:i+10] for i in range(0, len(f), 10)))
for k in range(3):
    print(f"  B_{k} =", [u for u in range(1, T+1) if psi[u-1] == str(k)])
    print(f"  A_{k} =", [j for j in range(T+1) if f[j] == str(k)])
