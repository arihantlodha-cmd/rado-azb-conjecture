"""Group-MUS of the local instance (no identification) at T = maxT+1: which psi-distances and f-positions are needed."""
import sys
from pysat.solvers import Cadical153
from rado import triples
from localD import maxT
def mus(a, b, D, T):
    P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
    base = 3*(2*T + 1); sp = lambda u: base + u; sf = lambda j: base + T + 1 + j
    S = Cadical153()
    for u in range(1, T+1): S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1): S.add_clause([F(j,0), F(j,1), F(j,2)])
    for tr in triples(a, b, T):
        for k in range(3): S.add_clause([-P(t,k) for t in tr] + [-sp(t) for t in tr])
    for i in range(T+1):
        for j in range(i+1, T+1):
            for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k), -sf(i), -sf(j), -sp(j-i)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    sel = [sf(j) for j in range(T+1)] + [sp(u) for u in range(1, T+1)]
    assert not S.solve(assumptions=sel)
    core = set(S.get_core() or sel); cur = [s for s in sel if s in core]
    i = 0
    while i < len(cur):
        trial = cur[:i] + cur[i+1:]
        if not S.solve(assumptions=trial):
            c = set(S.get_core()); cur = [s for s in trial if s in c]
        else: i += 1
    fpos = sorted(s - base - T - 1 for s in cur if s > base + T)
    ppos = sorted(s - base for s in cur if s <= base + T)
    return fpos, ppos
if __name__ == "__main__":
    a, b, D = map(int, sys.argv[1:4])
    T = maxT(a, b, D, D + 6*a) + 1
    fpos, ppos = mus(a, b, D, T)
    print(f"a={a} b={b} D={D} T={T}: |f|={len(fpos)} |psi|={len(ppos)}")
    print(" f:", fpos); print(" psi:", ppos)
