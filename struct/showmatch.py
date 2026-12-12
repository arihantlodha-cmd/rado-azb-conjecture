import sys, networkx as nx
a = int(sys.argv[1]); t = int(sys.argv[2]); G = set(map(int, sys.argv[3].split(","))) if len(sys.argv) > 3 and sys.argv[3] else set()
H = set(range(1, t)) - G; Phi = {2*a, t} | G | {2*a + h for h in H}; sig = 2*a + t
V = [v for v in range(1, sig) if v not in Phi and (sig - v) not in Phi]
g = nx.Graph(); g.add_nodes_from(V)
# prefer t-edges: weight 3 for t, 2 for G, 1 for long
for u in V:
    for d in Phi:
        if u + d in V: g.add_edge(u, u + d, weight={t: 3}.get(d, 2 if d < t else 1))
M = nx.max_weight_matching(g, maxcardinality=True)
need = len(V) - (a - 1); m = sum(1 for gg in G if (t - gg) in H)
print(f"a={a} t={t} G={sorted(G)} m={m} |V|={len(V)} matching {len(M)} need {need}")
E = sorted((min(e), max(e), max(e) - min(e)) for e in M)
print("  non-t edges:", [(u, v, d) for u, v, d in E if d != t])
un = sorted(set(V) - {x for e in M for x in e}); print("  unmatched:", un)
print("  V outside middle:", [v for v in V if v <= t or v >= 2*a])
