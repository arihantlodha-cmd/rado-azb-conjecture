#!/usr/bin/env python3
"""Structure test: psi(u) = chi(b u). Canonical chi restricted to multiples of b on [1, M-1] (M = a^2+a+1 = R2)
is the extremal 2-colouring {b,...,ab} vs rest. E1: count good 2-colourings of [1, M-1]. E2: largest n admitting a good
chi on [1,n] whose psi uses all 3 colours on [1, M-1]. E3: with psi fixed canonical on [1,M-1], largest good n."""
import sys
from pysat.solvers import Cadical153
from rado import conj, triples, in_range
v = lambda t, k: 3 * (t - 1) + k + 1
def base(a, b, n, ncol=3):
    S = Cadical153()
    for t in range(1, n + 1):
        S.add_clause([v(t, k) for k in range(ncol)])
        for k in range(3):
            for k2 in range(k + 1, 3): S.add_clause([-v(t, k), -v(t, k2)])
        for k in range(ncol, 3): S.add_clause([-v(t, k)])
    for T in triples(a, b, n):
        for k in range(ncol): S.add_clause([-v(t, k) for t in T])
    return S
def count2(a, b, m, lim=1000):
    S = base(a, b, m, 2); S.add_clause([v(1, 0)]); c = 0
    while c < lim and S.solve():
        mod = S.get_model(); c += 1
        S.add_clause([-v(t, k) for t in range(1, m + 1) for k in range(2) if mod[v(t, k) - 1] > 0])
    return c
def e2(a, b, M):
    # exists good chi on [1,n] with psi using 3 colours on [1, M-1]: aux "colour k used among b*1..b*(M-1)"
    def ok(n):
        S = base(a, b, n); top = 3 * n + 1
        for k in range(3): S.add_clause([v(b * u, k) for u in range(1, M) if b * u <= n])
        r = S.solve(); S.delete(); return r
    lo, hi = b * (M - 1), conj(a, b)
    if not ok(lo): return None
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid): lo = mid
        else: hi = mid - 1
    return lo
def canon_psi(a, b, u): return 0 if (u % b == 0 and u <= a * b) else 1
def e3(a, b, M):
    def ok(n):
        S = base(a, b, n)
        for u in range(1, M):
            if b * u <= n: S.add_clause([v(b * u, canon_psi(a, b, u))])
        r = S.solve(); S.delete(); return r
    lo, hi = b * (M - 1), conj(a, b)
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid): lo = mid
        else: hi = mid - 1
    return lo
if __name__ == "__main__":
    for ab in sys.argv[1:]:
        a, b = map(int, ab.split(",")); M = a * a + a + 1; N = conj(a, b)
        c = count2(a, b, M - 1)
        n2 = e2(a, b, M)
        n3 = e3(a, b, M)
        print(f"a={a} b={b} M={M} N={N}: #good 2-col of [1,M-1] (c(1)=0) = {c}; psi 3-coloured possible up to n={n2} (N-{N-n2 if n2 else '-'}); psi=canon -> max n={n3} (N-{N-n3})", flush=True)
