import sys, time, random
from rado import conj
from core import critical
a, b = int(sys.argv[1]), int(sys.argv[2]); N = conj(a, b)
for name in sys.argv[3:]:
    t0 = time.time()
    if name == "up": order = list(range(1, N + 1))
    elif name == "mid":  # delete the middle first, keep both ends (small and near-N elements)
        order = sorted(range(1, N + 1), key=lambda t: -min(t, N - t))
    elif name.startswith("rnd"): order = list(range(1, N + 1)); random.Random(int(name[3:])).shuffle(order)
    else: order = None
    C = critical(a, b, N, order)
    print(f"a={a} b={b} order={name}: |MUS|={len(C)} ({time.time()-t0:.0f}s)", flush=True)
