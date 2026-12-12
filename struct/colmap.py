"""Column map test. S valid (span 2a+t, ends in S, Delta 2a-free). Columns c in [0,a): rows 0,1,2 = c, c+a, c+2a.
Two-point columns: type01 (c,c+a in S), type12 (c+a,c+2a in S). Map: type01 c -> c+t, type12 c -> c+a-t (mod a).
Check: images empty, map injective, exceptions (c=0 type01, c=t type12) <= 1. Random valid S via SAT with random phases."""
import sys, random
from hlspan import build
from pysat.solvers import Cadical153
def check(a, t, pos):
    S = set(pos); n = 2*a + t + 1
    w = lambda c: sum((c + r*a) in S for r in range(3))
    two01 = [c for c in range(a) if c in S and c + a in S]
    two12 = [c for c in range(a) if c + a in S and c + 2*a in S]
    img = {}; fails = []
    for c in two01:
        d = (c + t) % a
        if c == 0: fails.append(("exc01", c)); continue
        if w(d) != 0: fails.append(("01nonempty", c, d)); continue
        if d in img: fails.append(("collide", c, img[d])); continue
        img[d] = ("01", c)
    for c in two12:
        d = (c + a - t) % a
        if c == t: fails.append(("exc12", c)); continue
        if w(d) != 0: fails.append(("12nonempty", c, d)); continue
        if d in img: fails.append(("collide", ("12", c), img[d])); continue
        img[d] = ("12", c)
    exc = sum(1 for f in fails if f[0].startswith("exc"))
    other = [f for f in fails if not f[0].startswith("exc")]
    return exc, other
a = int(sys.argv[1]); samples = int(sys.argv[2]); random.seed(7)
stats = {}
for t in range(1, a):
    n = 2*a + t + 1; bad = 0; exc2 = 0
    for s in range(samples):
        S, x, top = build(a, 10**6, n)
        S.set_phases([x(i) if random.random() < 0.5 else -x(i) for i in range(n)])
        if not S.solve(): break
        pos = [i for i in range(n) if S.get_model()[i] > 0]
        exc, other = check(a, t, pos)
        if exc > 1: exc2 += 1
        if other:
            bad += 1
            if bad <= 2: print(f"  t={t} fail {other[:3]} S={pos}")
    stats[t] = (bad, exc2)
print(f"a={a}: t -> (#samples with map failure, #with 2 exceptions):", stats, flush=True)
