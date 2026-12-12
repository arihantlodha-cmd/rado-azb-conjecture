#!/usr/bin/env python3
"""For each t in [1, N-1], the set of colours t can take in a good colouring with c(1)=0, c(b)=1 (forced)."""
import sys, json
from pysat.solvers import Cadical153
from rado import conj, triples
a, b = int(sys.argv[1]), int(sys.argv[2]); N = conj(a, b) - 1
v = lambda t, k: 3 * (t - 1) + k + 1
S = Cadical153()
for t in range(1, N + 1):
    S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for k in range(3):
        for k2 in range(k + 1, 3): S.add_clause([-v(t, k), -v(t, k2)])
for T in triples(a, b, N):
    for k in range(3): S.add_clause([-v(t, k) for t in T])
S.add_clause([v(1, 0)]); S.add_clause([v(b, 1)])
assert S.solve()
poss = {}
for t in range(1, N + 1):
    poss[t] = "".join(str(k) for k in range(3) if S.solve(assumptions=[v(t, k)]))
json.dump({"a": a, "b": b, "N1": N, "poss": poss}, open(f"canon_a{a}_b{b}.json", "w"))
def vb(x):
    k = 0
    while x % b == 0: x //= b; k += 1
    return min(k, 3)
for k in range(4):
    xs = [x for x in range(1, N + 1) if vb(x) == k]
    runs = []; s = 0
    for i in range(1, len(xs) + 1):
        if i == len(xs) or poss[xs[i]] != poss[xs[s]]:
            runs.append(f"[{xs[s]}..{xs[i-1]}]:{poss[xs[s]]}"); s = i
    print(f"a={a} b={b} v_b={k}{'+' if k == 3 else ''}: " + " ".join(runs))
