import sys
from rado import conj, solve
def vb(x, b):
    k = 0
    while x % b == 0: x //= b; k += 1
    return k
for a, b in [(int(x), int(y)) for x, y in (p.split(",") for p in sys.argv[1:])]:
    N = conj(a, b); res, col = solve(a, b, N - 1)
    print(f"a={a} b={b} N-1={N-1}  (ab={a*b}, a^2={a*a}, a^2 b={a*a*b}, ab^2={a*b*b})")
    for k in range(4):
        xs = [x for x in range(1, N) if min(vb(x, b), 3) == k]
        runs = []; s = 0
        for i in range(1, len(xs) + 1):
            if i == len(xs) or col[xs[i] - 1] != col[xs[s] - 1]:
                runs.append(f"[{xs[s]}..{xs[i-1]}]:{col[xs[s]-1]}"); s = i
        print(f"  v_b={k}{'+' if k == 3 else ''}: {len(runs)} runs: " + " ".join(runs[:40]) + (" ..." if len(runs) > 40 else ""))
