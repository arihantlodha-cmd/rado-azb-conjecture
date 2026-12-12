#!/usr/bin/env python3
"""Good 2-colourings of [1,K] (triples {bw, v, v+aw}): list the class C of b, as (multiples of b) + (others, as (r,pos) on lines)."""
import sys
from lift import base, v
a, b, K, lim = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
S = base(a, b, K, 2); S.add_clause([v(b, 0)])
n = 0; seen = []
while n < lim and S.solve():
    mod = S.get_model(); n += 1
    C = [t for t in range(1, K + 1) if mod[v(t, 0) - 1] > 0]
    mult = [t // b for t in C if t % b == 0]; oth = [t for t in C if t % b]
    print(f"#{n}: |C|={len(C)} C/b-multiples d={mult}  non-multiples={oth}  (lines: {[(t % a or a, (t - (t % a or a)) // a) for t in oth]})")
    S.add_clause([-v(t, k) for t in range(1, K + 1) for k in range(2) if mod[v(t, k) - 1] > 0])
print("total (capped):", n)
