"""Window law with (P) only for distances u <= L: max T (every w-window has all 3 colours)."""
import sys, time
from pysat.solvers import Cadical153
def sat(D, w, T, L):
    S = Cadical153()
    P = lambda u, k: 3*(u-1) + k + 1
    F = lambda j, k: 3*T + 3*j + k + 1
    for u in range(1, T+1):
        S.add_clause([P(u,0), P(u,1), P(u,2)])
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
    return S.solve()
if __name__ != "__main__": pass
else:
  D, w = int(sys.argv[1]), int(sys.argv[2])
  for L in map(int, sys.argv[3:]):
    t0 = time.time(); T = 3*w - 2; cap = 12*w
    while T <= cap and sat(D, w, T, L): T += max(1, w//4)
    print(f"D={D} w={w} L={L}: first UNSAT T found <= {T if T<=cap else '>cap'} (3w-2={3*w-2}) {time.time()-t0:.0f}s", flush=True)
