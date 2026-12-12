# f(K) = largest n admitting a good chi on [1,n] with psi = chi(b .) using all 3 colours on [1,K]
import sys
from pysat.solvers import Cadical153
from rado import conj, triples
v = lambda t, k: 3 * (t - 1) + k + 1
def ok(a, b, n, K):
    S = Cadical153()
    for t in range(1, n + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, n):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    for k in range(3): S.add_clause([v(b * u, k) for u in range(1, K + 1) if b * u <= n])
    r = S.solve(); S.delete(); return r
def f(a, b, K):
    lo, hi = b * K, conj(a, b)
    if not ok(a, b, lo, K): return None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(a, b, mid, K): lo = mid
        else: hi = mid - 1
    return lo
a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1; N = conj(a, b)
for K in [int(x) for x in sys.argv[3:]]:
    r = f(a, b, K); print(f"a={a} b={b} K={K}: f(K)={r} (N-{N-r if r else '-'}; N={N}, M={M})", flush=True)
