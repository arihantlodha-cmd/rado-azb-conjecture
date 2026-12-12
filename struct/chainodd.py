"""In residual graph R (Lemma P graph form), t-chains are paths. t-chains alone give alpha <= (N + #odd)/2.
Report how often #odd <= t-1-2m (t-chains alone suffice) and the max excess otherwise."""
import sys
a = int(sys.argv[1])
for t in range(1, a):
    sig = 2*a + t; tot = ok = 0; maxex = 0; ex_hist = {}
    for mask in range(1 << (t - 1)):
        G = {g for g in range(1, t) if mask >> (g - 1) & 1}; H = set(range(1, t)) - G
        Phi = {2*a, t} | G | {2*a + h for h in H}
        V = set(v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi)
        m = sum(1 for g in G if (t - g) in H)
        chains = {}
        for v in sorted(V):
            if v - t in V: chains[v] = chains.pop(v - t) + 1
            else: chains[v] = 1
        odd = sum(1 for l in chains.values() if l % 2)
        ex = odd - (t - 1 - 2*m); tot += 1
        if ex <= 0: ok += 1
        else: ex_hist[ex] = ex_hist.get(ex, 0) + 1; maxex = max(maxex, ex)
    print(f"a={a} t={t}: t-chains alone suffice {ok}/{tot}; excess histogram {dict(sorted(ex_hist.items()))}", flush=True)
