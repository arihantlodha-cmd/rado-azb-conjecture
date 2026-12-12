import sys, random
from rado import conj
from core import critical
for a in (5, 8, 11, 14, 17):
    b = 3; N = conj(a, b); best = None
    for seed in range(4):
        rnd = random.Random(seed); order = list(range(1, N + 1)); rnd.shuffle(order)
        C = critical(a, b, N, order if seed else None)
        if best is None or len(C) < len(best): best = C
    print(f"a={a} N={N} min critical size over 4 orders: {len(best)}", flush=True)
