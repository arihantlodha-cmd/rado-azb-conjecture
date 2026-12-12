"""Lemma P graph form. For F-set G subset [1,t-1] (small forbidden), H = complement: forbidden distances
Phi = {2a, t} u G u (2a+H). Remove N(0), N(sigma) and the ends: residual graph R. Lemma P <=> alpha(R) <= a-1.
Matching bound: alpha(R) <= |V(R)| - nu(R). Test whether nu(R) >= |V(R)| - (a-1) for all G (so a matching certifies)."""
import sys, itertools, networkx as nx
a = int(sys.argv[1]); tmax = int(sys.argv[2]) if len(sys.argv) > 2 else a - 1
for t in range(1, tmax + 1):
    sig = 2*a + t; bad = 0; worst = None; cnt = 0
    for mask in range(1 << (t - 1)):
        G = {g for g in range(1, t) if mask >> (g - 1) & 1}; H = set(range(1, t)) - G
        Phi = {2*a, t} | G | {2*a + h for h in H}
        V = [v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi]
        Vs = set(V); E = [(u, v) for u in V for v in V if u < v and (v - u) in Phi]
        g = nx.Graph(); g.add_nodes_from(V); g.add_edges_from(E)
        nu = len(nx.max_weight_matching(g, maxcardinality=True)); cnt += 1
        need = len(V) - (a - 1)
        if nu < need:
            bad += 1
            if worst is None or need - nu > worst[0]: worst = (need - nu, sorted(G), len(V), nu)
    print(f"a={a} t={t}: {cnt} G-sets, matching certificate fails for {bad}; worst {worst}", flush=True)
