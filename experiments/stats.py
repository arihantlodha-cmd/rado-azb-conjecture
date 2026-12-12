import sys, time
from pysat.solvers import Solver
from reduced import inst
from pysat.formula import CNF
def P_(u, k): return 3 * (u - 1) + k + 1
for ab in sys.argv[1:]:
    a, b = map(int, ab.split(",")); M = a*a + a + 1
    S0 = inst(a, b, M + 2*b)
    # rebuild clauses into a minisat-like solver with stats via accum_stats
    from pysat.solvers import Minisat22
    S = Minisat22(bootstrap_with=[])
    # pysat Cadical153 has no clause export; rebuild by re-running inst with a capturing class
    class Cap(list):
        def add_clause(self, c): self.append(list(c))
        def solve(self, **kw): return None
    import reduced
    old = reduced.Cadical153; reduced.Cadical153 = Cap
    cl = reduced.inst(a, b, M + 2*b); reduced.Cadical153 = old
    cl.append([P_(b, 0)])
    us = [b] + [u for u in range(1, M + 1) if u != b]
    for idx, u in enumerate(us): cl.append([-P_(u, 2)] + [P_(v, 1) for v in us[:idx]])
    S = Minisat22(bootstrap_with=cl); t0 = time.time(); r = S.solve()
    print(f"a={a} b={b}: {'SAT' if r else 'UNSAT'} {time.time()-t0:.1f}s stats={S.accum_stats()}", flush=True)
