"""Does a simple greedy matching certify Lemma P?  Rules tried, scanning x left to right, unmatched x matched to:
 A: smallest unmatched neighbour y > x;  B: prefer y = x+t, else smallest;  C: prefer smallest distance in Phi order (t first, then G asc, then 2a+H)."""
import sys
a = int(sys.argv[1])
def residual(a, t, G):
    H = set(range(1, t)) - G; Phi = {2*a, t} | G | {2*a + h for h in H}; sig = 2*a + t
    V = [v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi]
    m = sum(1 for g in G if (t - g) in H)
    return V, Phi, m
def greedy(V, Phi, order):
    Vs = set(V); used = set(); nu = 0
    for x in V:
        if x in used: continue
        for d in order:
            y = x + d
            if y in Vs and y not in used: used |= {x, y}; nu += 1; break
    return nu
fails = {k: 0 for k in "ABC"}; tot = 0
for t in range(1, a):
    for mask in range(1 << (t - 1)):
        G = {g for g in range(1, t) if mask >> (g - 1) & 1}
        V, Phi, m = residual(a, t, G); need = len(V) - (a - 1); tot += 1
        oA = sorted(Phi); oB = [t] + sorted(Phi - {t}); oC = [t] + sorted(G) + sorted(d for d in Phi if d >= 2*a)
        for k, o in zip("ABC", (oA, oB, oC)):
            if greedy(V, Phi, o) < need: fails[k] += 1
print(f"a={a}: {tot} cases; greedy failures {fails}")
