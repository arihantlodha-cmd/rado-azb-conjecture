"""For F subset [1,t] with t in F: graph on [0,2a+t] with edges at distances F, 2a, and 2a+q (q in [1,t] minus F).
Max independent set containing 0 and 2a+t. Claim: always <= a+1."""
import sys, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def maxind(a, t, F):
    n = 2*a + t + 1; dist = set(F) | {2*a} | {2*a + q for q in range(1, t+1) if q not in F}
    lo = 2; best = None
    for k in range(a + 2, a + 3):
        S = Cadical153(); x = lambda i: i + 1
        for i in range(n):
            for d in dist:
                if i + d < n: S.add_clause([-x(i), -x(i+d)])
        S.add_clause([x(0)]); S.add_clause([x(n-1)])
        enc = CardEnc.atleast(lits=[x(i) for i in range(n)], bound=k, top_id=n, encoding=EncType.seqcounter)
        for cl in enc.clauses: S.add_clause(cl)
        if S.solve():
            m = set(v for v in S.get_model() if v > 0)
            return k, "".join("#" if x(i) in m else "." for i in range(n))
    return None
a = int(sys.argv[1]); bad = 0; tot = 0
for t in range(1, a):
    for r in range(0, t):
        for Fs in itertools.combinations(range(1, t), r):
            F = set(Fs) | {t}; tot += 1
            res = maxind(a, t, F)
            if res: bad += 1; print("COUNTEREXAMPLE a+2:", a, t, sorted(F), res[1]) if bad <= 5 else None
print(f"a={a}: {tot} (t,F) cases, {bad} allow a+2 points", flush=True)
