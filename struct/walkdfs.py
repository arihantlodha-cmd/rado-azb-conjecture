"""Exact check of Claim Q': enumerate all walks c_0 (two-point), c_1..c_{k-1} (one point each), c_k (two-point) along +t in Z_a,
not using the step 0 -> t, such that W = {0, sigma} u (walk points) is valid (Delta(W) and Delta(W)+2a disjoint, t-free incl.).
Columns between must contain exactly the walk point (other rows empty) - automatically true in W. Report surviving walks."""
import sys
a = int(sys.argv[1]); ts = list(map(int, sys.argv[2:])) if len(sys.argv) > 2 else range(1, a)
def valid(W):
    D = set(); L = sorted(W)
    for i in range(len(L)):
        for j in range(i + 1, len(L)): D.add(L[j] - L[i])
    return not any(d + 2*a in D for d in D)
for t in ts:
    sig = 2*a + t; rows = lambda c: [0, 1, 2] if c <= t else [0, 1]
    pos = lambda c, r: c + r*a
    found = []; nodes = 0
    def two_sets(c): return [(0, 1), (1, 2)] if c <= t else [(0, 1)]
    def dfs(c, W, colset, path):
        global nodes
        nodes += 1
        if nodes > 2_000_000 or len(found) >= 3: return
        n = (c + t) % a
        if c == 0: return                        # would use step 0 -> t
        if n in colset: return
        for R in two_sets(n):                    # try to end
            pts = [pos(n, r) for r in R]
            if n == 0 and 0 not in pts: continue
            W2 = W | set(pts)
            if valid(W2): found.append(path + [(n, R)])
        for r in rows(n):                        # extend with a single
            p = pos(n, r)
            if n == 0 or n == t: continue        # col 0 / col t as single would force the 0->t step
            W2 = W | {p}
            if valid(W2): dfs(n, W2, colset | {n}, path + [(n, (r,))])
    for c0 in range(a):
        for R in two_sets(c0):
            pts = [pos(c0, r) for r in R]
            W = {0, sig} | set(pts)
            if c0 == 0 and 0 not in pts: continue
            if c0 == t and sig not in pts and 2 in [r for r in rows(c0)]: pass
            if not valid(W): continue
            dfs(c0, W, {c0}, [(c0, R)])
    print(f"a={a} t={t} ({'t<a/2' if 2*t < a else 't>=a/2'}): nodes {nodes}, non-special bad walks found: {len(found)} {found[:2]}", flush=True)
