"""Max line length for fixed D with / without the identification clauses (does the small-D bound need them?)."""
import sys
from pysat.solvers import Cadical153
from rado import triples
def build(a, b, ell, D, ident=True, psi2=True):
    M = a*a + a + 1; L = ell - 1
    P_ = lambda u, k: 3 * (u - 1) + k + 1
    F_ = lambda j, k: 3 * M + 3 * j + k + 1
    S = Cadical153()
    for u in range(1, M + 1): S.add_clause([P_(u, 0), P_(u, 1), P_(u, 2)])
    for j in range(L + 1): S.add_clause([F_(j, 0), F_(j, 1), F_(j, 2)])
    for T in triples(a, b, M):
        for k in range(3): S.add_clause([-P_(t, k) for t in T])
    for i in range(L + 1):
        for j in range(i + 1, min(L, i + M) + 1):
            for k in range(3): S.add_clause([-F_(i, k), -F_(j, k), -P_(j - i, k)])
    if ident:
        for j in range(L + 1):
            t = 1 + a * j
            if t % b == 0 and t // b <= M:
                for k in range(3): S.add_clause([-F_(j, k), P_(t // b, k)])
    if psi2:
        for u in range(1, D): S.add_clause([-P_(u, 2)])
        S.add_clause([P_(D, 2)])
        for k in (0, 1): S.add_clause([P_(u, k) for u in range(1, D)])
    return S
def maxlen(a, b, D, hi, **kw):
    lo = 2
    def ok(ell): S = build(a, b, ell, D, **kw); r = S.solve(); S.delete(); return r
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == '__main__':
    a, b = int(sys.argv[1]), int(sys.argv[2]); M = a*a + a + 1
    for D in [int(x) for x in sys.argv[3:]]:
        print(f"a={a} b={b} D={D}: with ident {maxlen(a, b, D, M + 2*b + 1)}  without ident {maxlen(a, b, D, M + 2*b + 1, ident=False)}", flush=True)
    print(f"a={a} b={b} no D constraint, no ident: {maxlen(a, b, 0, M + 2*b + 1, ident=False, psi2=False)}")
