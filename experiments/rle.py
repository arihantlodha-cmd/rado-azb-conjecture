import sys
from itertools import groupby
from localD import maxT
import importlib.util
spec = importlib.util.spec_from_file_location("sl", "showlocal.py")
src = open("showlocal.py").read().split("a, b, D, T = map")[0]
ns = {}; exec(src, ns); witness = ns["witness"]
def rle(w): return " ".join(f"{k}{len(list(g))}" for k, g in groupby(w))
a, b = int(sys.argv[1]), int(sys.argv[2])
for D in map(int, sys.argv[3:]):
    T = maxT(a, b, D, D + 4*a)
    psi, f = witness(a, b, D, T)
    print(f"D={D} T+1={T+1} (=D+2a+{T+1-D-2*a})")
    print("  psi:", rle("".join("abc"[x] for x in psi)))
    print("  f  :", rle("".join("abc"[x] for x in f)))
