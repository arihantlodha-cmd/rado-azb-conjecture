#!/usr/bin/env python3
"""Is the sub-instance S = {multiples of b} ∪ {t ≡ 1 mod a} inside [1, n] already UNSAT at n = N (and SAT at N-1)?"""
import sys, time
from pysat.solvers import Cadical153
from rado import conj, triples
def test(a, b, n, extra_lines=(1,)):
    S_el = sorted(set(range(b, n + 1, b)) | {t for r in extra_lines for t in range(r, n + 1, a)})
    idx = {t: i for i, t in enumerate(S_el)}
    v = lambda t, k: 3 * idx[t] + k + 1
    S = Cadical153()
    for t in S_el: S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    cnt = 0
    for T in triples(a, b, n, S_el):
        cnt += 1
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    S.add_clause([v(b, 0)])
    r = S.solve(); S.delete(); return r, len(S_el), cnt
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); N = conj(a, b); t0 = time.time()
    r1 = test(a, b, N); r0 = test(a, b, N - 1)
    print(f"a={a} b={b}: S at N: {'SAT' if r1[0] else 'UNSAT'} (|S|={r1[1]}, triples={r1[2]});  at N-1: {'SAT' if r0[0] else 'UNSAT'}  ({time.time()-t0:.0f}s)", flush=True)
