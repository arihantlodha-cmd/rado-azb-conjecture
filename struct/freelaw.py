"""Window law WITHOUT the D-structure: 3-colour f of [0,T]; every u in [1,T] must be avoided (no pair at distance u)
by at least one colour class; every w-window contains all 3 colours. Max T?"""
import sys, time
from pysat.solvers import Cadical153
def sat(w, T, L=None):
    L = L or T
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
    for s in range(0, T + 2 - w):
        for k in range(3): S.add_clause([F(j,k) for j in range(s, s+w)])
    S.add_clause([F(0,0)])  # colour symmetry
    r = S.solve()
    f = None
    if r:
        m = set(x for x in S.get_model() if x > 0)
        f = "".join(str(next(k for k in range(3) if F(j,k) in m)) for j in range(T+1))
    return r, f
if __name__ == "__main__":
    for w in map(int, sys.argv[1:]):
        t0 = time.time(); T = w; last = None
        while T <= 6*w:
            r, f = sat(w, T)
            if not r: break
            last = f; T += 1
        print(f"w={w}: max T = {T-1} (3w-2={3*w-2})  {time.time()-t0:.0f}s\n   {last}", flush=True)
