#!/usr/bin/env python3
"""Symbolic critical sets for R3(a x + b y = b z), b fixed, a symbolic.
Candidates: P(a) = c3 a^3 + c2 a^2 + c1 a + c0 with small integer coefficients. Evaluate at a large generic A,
keep values in [1, N(A)], build the colouring instance; UNSAT there means (generically) an UNSAT symbolic instance.
usage: symb.py b A c2max c1max c0max"""
import sys, time, itertools
from pysat.solvers import Cadical153
from rado import conj
import os
DENOMS = [int(x) for x in os.environ.get('DENOMS', '1').split(',')]

def build(b, A, polys):
    N = conj(A, b)
    val = {}
    for P in polys:
        w = P[0] * A**3 + P[1] * A**2 + P[2] * A + P[3]
        for d in DENOMS:
            if w % d == 0 and 1 <= w // d <= N: val.setdefault(w // d, (P, d))
    vals = sorted(val); S = set(vals)
    tri = set()
    for x in vals:
        if x % b: continue
        u = x // b; s = A * u
        for y in vals:
            z = y + s
            if z > N: break
            if z in S: tri.add(tuple(sorted({x, y, z})))
    return N, val, tri

def unsat(vals, tri, assumptions_sel=None):
    idx = {v: i for i, v in enumerate(vals)}
    S = Cadical153()
    for i in range(len(vals)): S.add_clause([3*i+1, 3*i+2, 3*i+3])
    for T in tri:
        for k in range(3): S.add_clause([-(3*idx[t]+k+1) for t in T])
    S.add_clause([3*idx[vals[-1]]+1])   # colour symmetry: top element colour 0
    r = S.solve(); S.delete(); return r is False

if __name__ == "__main__":
    b, A, c2m, c1m, c0m = map(int, sys.argv[1:6])
    polys = [(c3, c2, c1, c0) for c3 in (0, 1) for c2 in range(-c2m, c2m + 1) for c1 in range(-c1m, c1m + 1)
             for c0 in range(-c0m, c0m + 1)]
    t0 = time.time(); N, val, tri = build(b, A, polys)
    print(f"b={b} A={A} N={N} candidates={len(val)} triples={len(tri)} ({time.time()-t0:.1f}s)", flush=True)
    t0 = time.time(); print("UNSAT" if unsat(sorted(val), tri) else "SAT", f"{time.time()-t0:.1f}s")
