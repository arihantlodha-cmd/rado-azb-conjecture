"""For each G: min over steps g in G u {t} of #odd g-chains in R. Does some single step g certify (#odd_g <= t-1-2m)?"""
import sys
a = int(sys.argv[1])
def odd_chains(V, g):
    Vs = set(V); n = 0
    for v in V:
        if v - g in Vs: continue
        l = 0; w = v
        while w in Vs: l += 1; w += g
        n += l % 2
    return n
for t in range(1, a):
    sig = 2*a + t; fail = 0; tot = 0; ex = []
    for mask in range(1 << (t - 1)):
        G = {g for g in range(1, t) if mask >> (g - 1) & 1}; H = set(range(1, t)) - G
        Phi = {2*a, t} | G | {2*a + h for h in H}
        V = [v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi]
        m = sum(1 for g in G if (t - g) in H); tot += 1
        best = min((odd_chains(V, g), g) for g in sorted(G | {t}))
        if best[0] > t - 1 - 2*m:
            fail += 1
            if len(ex) < 3: ex.append((sorted(G), m, best))
    print(f"a={a} t={t}: single-step chain certificate fails {fail}/{tot}  e.g. {ex}", flush=True)
