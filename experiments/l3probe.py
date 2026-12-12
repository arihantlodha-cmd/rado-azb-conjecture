# structure of good colourings of [1, N-a-1] whose psi uses all 3 colours on [1, M-1]
import sys
from pysat.solvers import Cadical153
from rado import conj, triples
from canon import chi as canon
v = lambda t, k: 3 * (t - 1) + k + 1
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); M = a*a + a + 1; n = conj(a, b) - a - 1
    S = Cadical153()
    for t in range(1, n + 1):
        S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
        for k in range(3):
            for k2 in range(k + 1, 3): S.add_clause([-v(t, k), -v(t, k2)])
    for T in triples(a, b, n):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    for k in range(3): S.add_clause([v(b * u, k) for u in range(1, M)])
    S.add_clause([v(1, 0)]); S.add_clause([v(b, 1)])
    seen = set()
    for it in range(6):
        if not S.solve(): break
        m = S.get_model(); c = [None] + [next(k for k in range(3) if m[v(t, k) - 1] > 0) for t in range(1, n + 1)]
        odd = [u for u in range(1, M) if c[b * u] == 2]
        diff = sum(1 for t in range(1, n + 1) if c[t] != canon(t, a, b))
        print(f"a={a} b={b} n={n}: psi=2 at u={odd[:12]}{'...' if len(odd) > 12 else ''} (#{len(odd)}); differs from canonical at {diff} elements")
        S.add_clause([-v(b * u, 2) for u in odd])
