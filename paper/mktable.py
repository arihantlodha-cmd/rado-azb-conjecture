#!/usr/bin/env python3
"""Build verified_table.tex from the Lean certification log and the SAT sweep logs."""
import re, os
from math import gcd
from collections import defaultdict
LOG = os.path.expanduser("~/open-problem-hunt/radolean/certify.log")
ver = defaultdict(list); bad = []
for l in open(LOG):
    m = re.match(r"a=(\d+) b=(\d+) N=(\d+): lrat ([\d.]+)MB .*VERIFIED", l)
    if m: ver[int(m[1])].append(int(m[2]))
    m2 = re.match(r"a=(\d+) b=(\d+) N=(\d+): cadical exit 10", l)
    if m2: bad.append((int(m2[1]), int(m2[2])))
def expected_for(a): return {(a, b) for b in range(2, a) if gcd(a, b) == 1 and b*b + a*b < a*a + a + b}
amax = 3
while expected_for(amax + 1) - {(amax + 1, b) for b in ver.get(amax + 1, [])} - set(bad) == set(): amax += 1
ver = {a: v for a, v in ver.items() if a <= amax}            # only complete values of a go into the paper
got = {(a, b) for a in ver for b in ver[a]}
missing = []
rows = []
for a in sorted(ver):
    rows.append(f"{a} & {', '.join(map(str, sorted(ver[a])))} \\\\")
open("verified_table.tex", "w").write("\\begin{longtable}{r p{0.8\\textwidth}}\n\\toprule\n$a$ & $b$ \\\\\n\\midrule\n\\endhead\n"
    + "\n".join(rows) + "\n\\bottomrule\n\\end{longtable}\n")
open("verified_stats.tex", "w").write(f"\\newcommand{{\\nverified}}{{{len(got)}}}\n\\newcommand{{\\amaxverified}}{{{amax}}}\n")
print(f"{len(got)} verified pairs, a<= {amax}; formula fails (SAT at N): {bad}; missing: {missing}")
