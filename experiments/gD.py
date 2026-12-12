# g(D): largest n with a good chi on [1,n] such that psi(u)=chi(bu) is in {0,1} for u<D and psi(D)=2
import sys
from pysat.solvers import Cadical153
from rado import conj, triples
v = lambda t, k: 3 * (t - 1) + k + 1
def ok(a, b, n, D):
    S = Cadical153()
    for t in range(1, n + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, n):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    for u in range(1, D): S.add_clause([-v(b * u, 2)])
    S.add_clause([v(b * D, 2)])
    for k in (0, 1): S.add_clause([v(b * u, k) for u in range(1, D)])
    r = S.solve(); S.delete(); return r
def g(a, b, D):
    lo, hi = b * D, conj(a, b)
    if not ok(a, b, lo, D): return None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(a, b, mid, D): lo = mid
        else: hi = mid - 1
    return lo
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1; N = conj(a, b)
Ds = range(2, M + 1) if len(sys.argv) < 4 else [int(x) for x in sys.argv[3:]]
out = []
for D in Ds:
    r = g(a, b, D); out.append((D, r))
    print(f"D={D}: g={r}  aD+2ab={a*D+2*a*b}  diff={r - a*D - 2*a*b if r else None}", flush=True)
