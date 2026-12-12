import sys
from rado import conj
from core import critical
def fmt(t, a, b):
    N = conj(a, b)
    if t > N - a * b - 1: return f"N-{N-t}"
    v = 0; m = t
    while m % b == 0: m //= b; v += 1
    return f"{t}" + (f"=b{'^'+str(v) if v > 1 else ''}*{m}" if v else "")
for a, b in [(int(x), int(y)) for x, y in (p.split(",") for p in sys.argv[1:])]:
    N = conj(a, b); C = critical(a, b, N)
    print(f"a={a} b={b} N={N} |C|={len(C)}  ab={a*b} a^2b={a*a*b} ab^2={a*b*b}")
    print("  " + ", ".join(fmt(t, a, b) for t in C))
