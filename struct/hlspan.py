"""Pure HL set problem with prescribed span 2a+t: S subset [0,2a+t], 0 and 2a+t in S, b not in Delta(S), Delta(S) 2a-free.
Print max |S| for each t, next to mu_b(2a+1)."""
import sys, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def mu(L, b):
    q, s = divmod(L, b); return s*((q+2)//2) + (b-s)*((q+1)//2)
def build(a, b, n):
    S = Cadical153(); x = lambda i: i + 1; top = n; d = {}
    for u in range(1, n):
        top += 1; d[u] = top; pairs = []
        for i in range(n - u):
            top += 1; p = top; pairs.append(p)
            S.add_clause([-p, x(i)]); S.add_clause([-p, x(i+u)]); S.add_clause([p, -x(i), -x(i+u)])
        S.add_clause([-d[u]] + pairs)
        for p in pairs: S.add_clause([d[u], -p])
    for i in range(n - b): S.add_clause([-x(i), -x(i+b)])
    for v in range(1, n - 2*a): S.add_clause([-d[v], -d[v + 2*a]])
    S.add_clause([x(0)]); S.add_clause([x(n-1)])
    return S, x, top
def maxS(a, b, n):
    lo, hi = 0, n
    while lo < hi:
        mid = (lo + hi + 1)//2
        S, x, top = build(a, b, n)
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=mid, top_id=top, encoding=EncType.seqcounter)
        ok = S.solve(assumptions=[]) if not enc.clauses else None
        for cl in enc.clauses: S.add_clause(cl)
        ok = S.solve()
        if ok: lo = mid
        else: hi = mid - 1
    return lo
if __name__ == "__main__":
 for arg in sys.argv[1:]:
     a, b = map(int, arg.split(","))
     out = []
     for t in range(1, a):
         out.append(maxS(a, b, 2*a + t + 1))
     print(f"a={a} b={b} mu_b(2a+1)={mu(2*a+1,b)}  max|S| for span 2a+t, t=1..a-1: {out}", flush=True)
