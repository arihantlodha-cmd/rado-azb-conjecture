import sys
from rado import conj, solve
def runs(col):
    out = []; s = 0
    for i in range(1, len(col) + 1):
        if i == len(col) or col[i] != col[s]: out.append((s + 1, i, col[s])); s = i
    return out
for a, b in [(int(x), int(y)) for x, y in (p.split(",") for p in sys.argv[1:])]:
    N = conj(a, b); res, col = solve(a, b, N - 1)
    R = runs(col)
    print(f"a={a} b={b} N-1={N-1} runs={len(R)}")
    print("  " + " ".join(f"[{s}-{e}]:{k}" for s, e, k in R[:60]) + (" ..." if len(R) > 60 else ""))
