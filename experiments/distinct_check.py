"""Line Lemma instance built directly on elements, excluding solutions with x == y. UNSAT => value holds for distinct solutions too."""
import sys
from math import gcd
from pysat.solvers import Cadical153
def check(a, b, distinct=True):
    M = a*a + a + 1; L = M + 2*b
    E = sorted(set([b*(u+1) for u in range(M)] + [1 + a*j for j in range(L + 1)])); Es = set(E)
    idx = {t: i for i, t in enumerate(E)}; v = lambda t, k: 3*idx[t] + k + 1
    S = Cadical153()
    for t in E: S.add_clause([v(t,0), v(t,1), v(t,2)])
    n = 0
    for x in E:
        if x % b: continue
        for y in E:
            z = y + a*(x//b)
            if z in Es and not (distinct and x == y):
                n += 1
                for k in range(3): S.add_clause([-v(x,k), -v(y,k), -v(z,k)])
    S.add_clause([v(b, 0)])
    r = S.solve(); S.delete(); return r, n
for a in range(4, 25):
    for b in range(2, a):
        if gcd(a, b) == 1 and b*b + a*b < a*a + a + b and not (b == 2 and a in (3, 5)):
            r, n = check(a, b)
            if r: print(f"a={a} b={b}: SAT when x==y solutions are excluded!", flush=True)
print("done: all other pairs UNSAT with distinct solutions only")
