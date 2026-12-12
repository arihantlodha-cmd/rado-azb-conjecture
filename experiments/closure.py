#!/usr/bin/env python3
"""Symbolic critical sets for R3(a x + b y = b z) <= N(a,b) = a^3 + a^2 + (2b+1) a + 1 (AZB Conjecture 1.1),
in the style of Chang-De Loera-Wesley Lemma 4.5: elements are integer polynomials in (a, b); a solution triple is
(b u, y, y + a u) with u, y, y + a u in the set and the identity holding as polynomials. If the symbolic colouring
instance is UNSAT and every element p satisfies 1 <= p(a,b) <= N(a,b) on a region A, then R3 <= N on A.

Polynomials: dict {(i, j): c} for c a^i b^j. Fingerprints: values at random points modulo a large prime.
usage: closure.py rounds maxsize
"""
import sys, random, time
from pysat.solvers import Cadical153

PR = (1 << 61) - 1
rng = random.Random(7)
FP = [(rng.randrange(10**6, 10**9), rng.randrange(10**6, 10**9)) for _ in range(2)]
# sample points inside the conjecture's region (a > b >= 3, a^2 + a + b > b^2 + ab, gcd = 1), a >= 20
SAMPLES = [(20, 3), (23, 11), (31, 3), (31, 18), (40, 7), (41, 24), (64, 3), (65, 39), (101, 3), (101, 60),
           (150, 89), (199, 5), (257, 155), (500, 3), (501, 307), (1000, 611)]

def P(d): return tuple(sorted((k, v) for k, v in d.items() if v))
def add(p, q, s=1):
    d = dict(p)
    for k, v in q: d[k] = d.get(k, 0) + s * v
    return P(d)
def shift(p, di, dj): return P({(i + di, j + dj): v for (i, j), v in p})
def divb(p):
    if all(j >= 1 for (i, j), v in p): return P({(i, j - 1): v for (i, j), v in p})
    return None
def ev(p, a, b): return sum(v * a**i * b**j for (i, j), v in p)
def fp(p): return tuple(sum(v * pow(a, i, PR) * pow(b, j, PR) for (i, j), v in p) % PR for a, b in FP)
def show(p):
    t = []
    for (i, j), v in sorted(p, reverse=True):
        m = ("a" + (f"^{i}" if i > 1 else "") if i else "") + ("b" + (f"^{j}" if j > 1 else "") if j else "")
        t.append(f"{'+' if v > 0 else '-'}{abs(v) if abs(v) != 1 or not m else ''}{m}")
    s = "".join(t); return s[1:] if s.startswith("+") else s

ONE = P({(0, 0): 1}); A = P({(1, 0): 1}); B = P({(0, 1): 1})
NPOLY = P({(3, 0): 1, (2, 0): 1, (1, 1): 2, (1, 0): 1, (0, 0): 1})
def Nval(a, b): return a**3 + a**2 + (2*b + 1)*a + 1
def in_range(p): return all(1 <= ev(p, a, b) <= Nval(a, b) for a, b in SAMPLES)

def lin(*terms):  # lin((c, i, j), ...) -> polynomial
    d = {}
    for c, i, j in terms: d[(i, j)] = d.get((i, j), 0) + c
    return P(d)

def seeds():
    S = set()
    base = [lin((1, 0, 0)), lin((1, 1, 0)), lin((1, 2, 0)), lin((1, 2, 0), (1, 1, 0)), lin((1, 2, 0), (1, 1, 0), (1, 0, 0)),
            lin((1, 1, 1)), lin((1, 0, 1)), lin((1, 0, 2)), lin((1, 1, 2)), lin((1, 2, 1)), lin((1, 3, 0))]
    for p in base:
        for q in (p, shift(p, 0, 1)):
            for c in (-1, 0, 1):
                r = add(q, ONE, c)
                if in_range(r): S.add(r)
    for k in (0, 1, 2):  # near N: N - k, N - b - k, N - ab - k, N - 2ab - k
        for off in (P({}), B, lin((1, 1, 1)), lin((2, 1, 1))):
            r = add(add(NPOLY, off, -1), ONE, -k)
            if in_range(r): S.add(r)
    return S

def closure(S, rounds, maxsize, gens):
    S = set(S)
    for rd in range(rounds):
        new = set()
        U = set(gens) | {divb(p) for p in S if divb(p)}
        Ul = [u for u in U if u and in_range(u)]
        Sl = sorted(S)
        for u in Ul:
            au = shift(u, 1, 0); bu = shift(u, 0, 1)
            if in_range(bu): new.add(bu)
            for y in Sl:
                for s in (1, -1):
                    z = add(y, au, s)
                    if z not in S and z not in new and in_range(z): new.add(z)
            if len(S) + len(new) > maxsize: break
        S |= new
        print(f"  round {rd+1}: |S| = {len(S)}", flush=True)
        if len(S) > maxsize: break
    return S

def instance(S):
    Sl = sorted(S); fps = {fp(p): i for i, p in enumerate(Sl)}
    ua = [(i, divb(p)) for i, p in enumerate(Sl) if divb(p)]
    yf = [fp(p) for p in Sl]
    tri = set()
    for i, u in ua:
        fu = fp(u); au = tuple(a * f % PR for (a, _), f in zip(FP, fu))
        for j, fy in enumerate(yf):
            fz = tuple((x + y) % PR for x, y in zip(fy, au))
            k = fps.get(fz)
            if k is not None: tri.add(tuple(sorted({i, j, k})))
    return Sl, tri

def sat(n, tri):
    S = Cadical153()
    for i in range(n): S.add_clause([3*i+1, 3*i+2, 3*i+3])
    for T in tri:
        for c in range(3): S.add_clause([-(3*t+c+1) for t in T])
    r = S.solve(); S.delete(); return r

if __name__ == "__main__":
    rounds, maxsize = int(sys.argv[1]), int(sys.argv[2])
    S = seeds(); print(f"seeds: {len(S)}")
    gens = {lin((1, 0, 0)), lin((1, 1, 0)), lin((1, 1, 0), (1, 0, 0)), lin((1, 2, 0)), lin((1, 2, 0), (1, 1, 0)),
            lin((1, 2, 0), (1, 1, 0), (1, 0, 0)), lin((1, 0, 1)), lin((1, 1, 1)), lin((1, 1, 0), (-1, 0, 0))}
    t0 = time.time(); S = closure(S, rounds, maxsize, gens); print(f"closure {time.time()-t0:.0f}s")
    t0 = time.time(); Sl, tri = instance(S); print(f"|S|={len(Sl)} triples={len(tri)} ({time.time()-t0:.0f}s)")
    t0 = time.time(); r = sat(len(Sl), tri); print("SAT" if r else "UNSAT", f"{time.time()-t0:.1f}s")
