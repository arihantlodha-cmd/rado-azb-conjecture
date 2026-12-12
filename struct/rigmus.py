"""Short-middle rigidity: D large, middle [D, D+w]. Find which f-positions and psi-distances matter (group MUS by deletion)."""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
D, w = map(int, sys.argv[1:3]); T = 2*D + w
P = lambda u, k: 3*(u-1) + k + 1; F = lambda j, k: 3*T + 3*j + k + 1
def build(pos, dists):
    S = Cadical153(); top = 6*T + 10
    for u in range(1, T+1):
        S.add_clause([P(u,0), P(u,1), P(u,2)])
    for j in range(T+1):
        S.add_clause([F(j,0), F(j,1), F(j,2)])
        for k in range(3):
            for l in range(k+1, 3): S.add_clause([-F(j,k), -F(j,l)])
    for i in pos:
        for j in pos:
            if i < j and (j - i) in dists:
                for k in range(3): S.add_clause([-F(i,k), -F(j,k), -P(j-i,k)])
    for u in range(1, D): S.add_clause([-P(u,2)])
    S.add_clause([P(D,2)])
    for k in (0,1): S.add_clause([P(u,k) for u in range(1, D)])
    for k in range(3):
        enc = CardEnc.atleast(lits=[F(j,k) for j in range(D, D+w+1)], bound=3, top_id=top, encoding=EncType.seqcounter)
        top = max(top, enc.nv)
        for c in enc.clauses: S.add_clause(c)
    r = S.solve(); S.delete(); return r
pos = set(range(T+1)); dists = set(range(1, T+1))
assert not build(pos, dists)
for j in sorted(pos):
    if not build(pos - {j}, dists): pos.discard(j)
for d in sorted(dists):
    if not build(pos, dists - {d}): dists.discard(d)
print(f"D={D} w={w}: needed positions {sorted(pos)}")
print(f"   needed distances {sorted(dists)}")
