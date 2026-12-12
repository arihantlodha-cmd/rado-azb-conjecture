# view a forcing set in line coordinates: t = r + a j (r in [1,a]); multiples of b also as owners u = t/b
import sys, json
from rado import conj
from core import critical
a, b = int(sys.argv[1]), int(sys.argv[2]); N = conj(a, b)
try: C = json.load(open(f"core_a{a}_b{b}.json"))["C"]
except FileNotFoundError:
    C = critical(a, b, N); json.dump({"a": a, "b": b, "N": N, "C": C}, open(f"core_a{a}_b{b}.json", "w"))
lines = {}
for t in C:
    r = t % a or a; lines.setdefault(r, []).append((t - r) // a)
print(f"a={a} b={b} N={N} |C|={len(C)}  line length ~ M+2b = {a*a+a+1+2*b}; b^-1 mod a = {pow(b,-1,a)}")
for r in sorted(lines, key=lambda r: -len(lines[r])):
    js = sorted(lines[r]); mb = [j for j in js if (r + a * j) % b == 0]
    print(f" r={r:3d} (#{len(js):3d}) j: {js}")
