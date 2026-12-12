#!/usr/bin/env python3
"""3-colour Rado numbers of E: a x + b y = b z (AZB notation E(3,0;a,b,b)), gcd(a,b) = 1.
Every solution has x = b u, z = y + a u (u, y >= 1), so a colouring of [1,N] is good iff
no {b u, y, y + a u} (u, y >= 1, y + a u <= N) is monochromatic. Solutions may repeat values.
Conjecture 1.1 of Ahmed-Zaman-Bright (arXiv 2505.12085): for coprime a > b >= 3 with a^2+a+b > b^2+ab,
R3 = a^3 + a^2 + (2b+1) a + 1 (lower bound = their Thm 1.3; upper bound open)."""
import sys, time
from math import gcd
from pysat.solvers import Cadical153

def conj(a, b): return a**3 + a**2 + (2*b + 1)*a + 1
def in_range(a, b): return gcd(a, b) == 1 and a > b >= 3 and a*a + a + b > b*b + a*b

def triples(a, b, N, elems=None):
    """all solution triples (as sorted tuples of distinct values) inside elems (default [1,N])"""
    E = set(range(1, N + 1)) if elems is None else set(elems)
    out = set()
    for u in range(1, N // b + 1):
        x = b * u
        if x not in E: continue
        for y in range(1, N - a * u + 1):
            z = y + a * u
            if y in E and z in E: out.add(tuple(sorted({x, y, z})))
    return out

def solve(a, b, N, budget=None, sb=True):
    v = lambda t, k: 3 * (t - 1) + k + 1
    S = Cadical153()
    for t in range(1, N + 1): S.add_clause([v(t, 0), v(t, 1), v(t, 2)])
    for T in triples(a, b, N):
        for k in range(3): S.add_clause([-v(t, k) for t in T])
    if sb:  # colour symmetry: c(1) = 0, and colour 2 only after colour 1 has appeared
        S.add_clause([v(1, 0)])
        nv = 3 * N; used1 = {}
        for t in range(1, N + 1):
            nv += 1; used1[t] = nv                      # used1[t] <-> some t' <= t has colour 1
            S.add_clause([-v(t, 1), used1[t]])
            if t > 1: S.add_clause([-used1[t - 1], used1[t]])
            S.add_clause([-used1[t], v(t, 1)] + ([used1[t - 1]] if t > 1 else []))
            S.add_clause([-v(t, 2)] + ([used1[t - 1]] if t > 1 else []))
    if budget: S.conf_budget(budget); res = S.solve_limited()
    else: res = S.solve()
    col = None
    if res:
        M = set(l for l in S.get_model() if l > 0)
        col = [next(k for k in range(3) if v(t, k) in M) for t in range(1, N + 1)]
    S.delete()
    return res, col

if __name__ == "__main__":
    a, b = int(sys.argv[1]), int(sys.argv[2])
    N = conj(a, b)
    for n in (N - 1, N):
        t0 = time.time(); res, col = solve(a, b, n)
        if col:
            assert not any(len({col[t - 1] for t in T}) == 1 for T in triples(a, b, n))
        print(f"a={a} b={b} range={in_range(a,b)} N={n}: {'SAT' if res else 'UNSAT' if res is False else 'UNKNOWN'} {time.time()-t0:.1f}s", flush=True)
