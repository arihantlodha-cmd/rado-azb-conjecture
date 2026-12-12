"""Full problem on [1,n]: is there a good 3-colouring at n = N3 when x == y solutions are ignored?"""
import sys
from pysat.solvers import Cadical153
def good(a, b, n, distinct):
    v = lambda t, k: 3*(t-1) + k + 1
    S = Cadical153()
    for t in range(1, n+1): S.add_clause([v(t,0), v(t,1), v(t,2)])
    for x in range(b, n+1, b):
        for y in range(1, n+1 - a*(x//b)):
            if distinct and x == y: continue
            z = y + a*(x//b)
            for k in range(3): S.add_clause([-v(x,k), -v(y,k), -v(z,k)])
    S.add_clause([v(b,0)])
    r = S.solve(); S.delete(); return r
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); N = a**3 + a**2 + (2*b+1)*a + 1
    print(f"a={a} b={b} N={N}: all solutions -> [1,N] {'SAT' if good(a,b,N,False) else 'UNSAT'}; distinct only -> [1,N] {'SAT' if good(a,b,N,True) else 'UNSAT'}", flush=True)
