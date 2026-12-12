"""Print a long configuration for the window law with (P) only for u <= L, and its minimal periods."""
import sys
from pysat.solvers import Cadical153
import vdrange
D, w, L, T = map(int, sys.argv[1:5])
# re-build to get model
S = Cadical153()
P = lambda u, k: 3*(u-1) + k + 1
F = lambda j, k: 3*T + 3*j + k + 1
for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
for j in range(T+1):
    S.add_clause([F(j,0), F(j,1), F(j,2)])
    for k in range(3):
        for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
for i in range(T+1):
    for j in range(i+1, min(T, i+L)+1):
        for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
for u in range(1, D): S.add_clause([-P(u,2)])
S.add_clause([P(D,2)])
for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
for s in range(0, T + 2 - w):
    for k in range(3): S.add_clause([F(j,k) for j in range(s, s+w)])
for t in range(int(sys.argv[5]) if len(sys.argv) > 5 else 2):
    if not S.solve(): print("UNSAT"); break
    m = set(x for x in S.get_model() if x > 0)
    f = [next(k for k in range(3) if F(j,k) in m) for j in range(T+1)]
    psi = [next(k for k in range(3) if P(u,k) in m) for u in range(1, L+1)]
    s = "".join(map(str, f))
    per = [p for p in range(1, T//2) if all(f[j] == f[j+p] for j in range(T+1-p))]
    print("f  :", s); print("psi:", "".join(map(str, psi)), " periods:", per[:3], " counts", [f.count(k) for k in range(3)])
    S.add_clause([-F(j, f[j]) for j in range(T+1)])
