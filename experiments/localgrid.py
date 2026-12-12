"""T_local(D) - D in units of a, over a grid of (b, D) for fixed a. No identification."""
import sys
from math import gcd
from localD import maxT
a = int(sys.argv[1])
bs = [b for b in map(int, sys.argv[2].split(",")) if gcd(a, b) == 1]
Ds = [max(3, int(float(x)*a)) if "." in x else int(x) for x in sys.argv[3].split(",")]
for b in bs:
    row = []
    for D in Ds:
        t = maxT(a, b, D, D + 6*a)
        row.append(f"D={D}:{(t + 1 - D)/a:+.2f}a")
    print(f"a={a} b={b}: " + "  ".join(row), flush=True)
