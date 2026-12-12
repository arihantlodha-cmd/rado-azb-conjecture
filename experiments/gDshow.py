# show an extremal colouring for given D (third colour first appears in psi at D), in line form
import sys
from pysat.solvers import Cadical153
from rado import conj, triples
v = lambda t, k: 3 * (t - 1) + k + 1
a, b, D = map(int, sys.argv[1:4]); n = a * D + 2 * a * b
S = Cadical153()
for t in range(1, n + 1):
    S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for k in range(3):
        for k2 in range(k + 1, 3): S.add_clause([-v(t, k), -v(t, k2)])
for T in triples(a, b, n):
    for k in range(3): S.add_clause([-v(t, k) for t in T])
for u in range(1, D): S.add_clause([-v(b * u, 2)])
S.add_clause([v(b * D, 2)]); S.add_clause([v(b, 1)])
for k in (0, 1): S.add_clause([v(b * u, k) for u in range(1, D)])
print("SAT" if S.solve() else "UNSAT")
m = S.get_model(); c = [None] + [next(k for k in range(3) if m[v(t, k) - 1] > 0) for t in range(1, n + 1)]
print("psi on [1, (n-1)/a]:", "".join(str(c[b * u]) for u in range(1, (n - 1) // a + 1) if b * u <= n))
for r in range(1, a + 1):
    print(f"r={r:2d}: " + "".join(("." if (r + a * j) % b else "") + str(c[r + a * j]) if False else str(c[r + a * j]) for j in range((n - r) // a + 1)))
