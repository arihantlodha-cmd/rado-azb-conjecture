#!/usr/bin/env python3
"""Constraint propagation + failed-literal probing on a x + b y = b z colourings of [1, n].
Domains D[t] subset {0,1,2}. Rule: if two members of a solution triple are fixed to colour c, remove c from the third.
Probe: if D[t] = {c} assumed leads to a wipe-out under propagation, remove c from D[t]. Repeat to fixpoint."""
import sys
from collections import defaultdict
from rado import conj, triples

def setup(a, b, n):
    T = list(triples(a, b, n)); inc = defaultdict(list)
    for i, tr in enumerate(T):
        for t in tr: inc[t].append(i)
    return T, inc

def prop(D, T, inc, queue):
    D = {t: set(s) for t, s in D.items()}
    while queue:
        t = queue.pop()
        if len(D[t]) != 1: continue
        (c,) = D[t]
        for i in inc[t]:
            tr = T[i]
            others = [s for s in tr if s != t]
            if len(tr) == 2:
                s = others[0]
                if c in D[s]:
                    D[s].discard(c)
                    if not D[s]: return None
                    if len(D[s]) == 1: queue.append(s)
            else:
                s1, s2 = others
                for p, q in ((s1, s2), (s2, s1)):
                    if D[p] == {c} and c in D[q]:
                        D[q].discard(c)
                        if not D[q]: return None
                        if len(D[q]) == 1: queue.append(q)
    return D

def run(a, b, n, fixed, probe=True, verbose=False):
    T, inc = setup(a, b, n)
    D = {t: {0, 1, 2} for t in range(1, n + 1)}
    for t, c in fixed.items(): D[t] = {c}
    D = prop(D, T, inc, list(fixed))
    if D is None: return "CONTRADICTION (propagation)", 0
    rounds = 0
    while probe:
        changed = False; rounds += 1
        for t in range(1, n + 1):
            if len(D[t]) == 1: continue
            for c in sorted(D[t]):
                D2 = dict(D); D2[t] = {c}
                if prop(D2, T, inc, [t]) is None:
                    D[t] = D[t] - {c}; changed = True
                    if not D[t]: return f"CONTRADICTION (probe round {rounds}, t={t})", rounds
                    D = prop(D, T, inc, [t]) if len(D[t]) == 1 else D
                    if D is None: return f"CONTRADICTION (after probe round {rounds})", rounds
        if not changed: break
    fixedn = sum(1 for t in D if len(D[t]) == 1)
    return f"stuck: {fixedn}/{n} fixed after {rounds} probe rounds", rounds

if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2]); N = conj(a, b)
    for n in (N - 1, N):
        print(f"a={a} b={b} n={n}:", run(a, b, n, {1: 0, b: 1})[0], flush=True)
