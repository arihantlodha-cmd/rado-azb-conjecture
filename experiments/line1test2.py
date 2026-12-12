import sys, time
from pysat.solvers import Cadical153
from rado import conj, triples
def test(a, b, n, Ubound):
    S_el = sorted(set(range(b, b * Ubound + 1, b)) | set(range(1, n + 1, a)))
    idx = {t: i for i, t in enumerate(S_el)}
    v = lambda t, k: 3 * idx[t] + k + 1
    S = Cadical153()
    for t in S_el: S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, n, S_el):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    S.add_clause([v(b, 0)])
    r = S.solve(); S.delete(); return r, len(S_el)
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); N = conj(a, b); M = a*a + a + 1; L = M + 2*b
    out = []
    for U in (L, L - 1, M, M - 1, a * a, (a * a) // 2):
        r = test(a, b, N, U); out.append(f"U={U}:{'SAT' if r[0] else 'UNSAT'}({r[1]})")
    print(f"a={a} b={b} M={M} L=M+2b={L}: " + " ".join(out), flush=True)
