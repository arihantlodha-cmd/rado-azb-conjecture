"""alpha(R) for every G (Lemma P graph form); list tight G (alpha = a-1) per t, with m and an optimal set."""
import sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
a = int(sys.argv[1]); ts = list(map(int, sys.argv[2:])) or range(1, a)
def alpha(V, Phi):
    idx = {v: i + 1 for i, v in enumerate(V)}
    best = 0; sol = None
    for k in range(len(V), 0, -1):
        s = Cadical153()
        for u in V:
            for d in Phi:
                if u + d in idx: s.add_clause([-idx[u], -idx[u + d]])
        enc = CardEnc.atleast(lits=list(idx.values()), bound=k, top_id=len(V), encoding=EncType.seqcounter)
        for c in enc.clauses: s.add_clause(c)
        if s.solve():
            return k, [v for v in V if s.get_model()[idx[v] - 1] > 0]
        if k < a - 3: return None, None
    return 0, []
for t in ts:
    sig = 2*a + t; tight = []; hist = {}
    for mask in range(1 << (t - 1)):
        G = {g for g in range(1, t) if mask >> (g - 1) & 1}; H = set(range(1, t)) - G
        Phi = {2*a, t} | G | {2*a + h for h in H}
        V = [v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi]
        m = sum(1 for g in G if (t - g) in H)
        al, sol = alpha(V, Phi)
        hist[al] = hist.get(al, 0) + 1
        if al == a - 1: tight.append((sorted(G), m, sol))
    print(f"a={a} t={t}: alpha histogram {dict(sorted(hist.items(), key=lambda kv: (kv[0] is None, kv[0] or 0)))}; tight {len(tight)}", flush=True)
    for G, m, sol in tight[:6]: print(f"    G={G} m={m} S-interior={sol}")
