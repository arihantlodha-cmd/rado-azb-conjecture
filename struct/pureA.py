"""Pure Lemma A: 3-colourings f of [0,n] with Delta_0∩Delta_1∩Delta_2 = ∅ (no psi structure at all),
every h-window containing all 3 colours. Report max n and an extremal f."""
import sys
from pysat.solvers import Cadical153
def build(n, h):
    F = lambda j, k: 3*j + k + 1
    S = Cadical153(); top = 3*(n+1)
    for j in range(n+1):
        S.add_clause([F(j,0), F(j,1), F(j,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
    for d in range(1, n+1):
        # psi(d) = k means class k avoids d
        Q = [top+1, top+2, top+3]; top += 3
        S.add_clause(Q)
        for i in range(n+1-d):
            for k in range(3): S.add_clause([-Q[k], -F(i,k), -F(i+d,k)])
    for s in range(0, n + 2 - h):
        for k in range(3): S.add_clause([F(j,k) for j in range(s, s+h)])
    return S, F
for h in map(int, sys.argv[1:]):
    n = h
    while True:
        S, F = build(n+1, h)
        if not S.solve(): break
        n += 1; m = set(x for x in S.get_model() if x > 0)
        best = ''.join(str(next(k for k in range(3) if F(j,k) in m)) for j in range(n+1))
    print(f"h={h}: max n = {n} (3h-3 = {3*h-3})  f = {best}", flush=True)
