#!/usr/bin/env python3
"""Candidate canonical colouring chi* of [1, N-1], N = a^3 + a^2 + (2b+1)a + 1, for a x + b y = b z."""
import sys
from math import gcd
from rado import conj, in_range
def chi(t, a, b):
    N = conj(a, b)
    if t >= N - a * b: return 0
    if t % b: return 0 if t < a * b else 2
    if t % (b * b) == 0 and t <= a * b * b: return 0
    if t <= b * (a * a + a): return 1
    return 2
def bad(a, b, n):
    c = [None] + [chi(t, a, b) for t in range(1, n + 1)]
    for u in range(1, n // b + 1):
        x = b * u; cx = c[x]
        for y in range(1, n - a * u + 1):
            if c[y] == cx and c[y + a * u] == cx: return (x, y, y + a * u)
    return None
if __name__ == "__main__":
    ok = fail = 0
    for b in range(3, 12):
        for a in range(b + 1, 40):
            if not in_range(a, b): continue
            w = bad(a, b, conj(a, b) - 1)
            if w: fail += 1; print(f"a={a} b={b}: FAIL {w}") if fail <= 15 else None
            else: ok += 1
    print(f"good: {ok}, failed: {fail}")
