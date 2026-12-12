#!/usr/bin/env python3
"""For each pair: dump CNF (Lean exe), CaDiCaL LRAT, write Radolean/Certs/R_a_b.lean, check with Lean. Sequential, niced."""
import os, subprocess, sys, time
from math import gcd
ROOT = os.path.expanduser("~/open-problem-hunt/radolean")
CAD = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical")
LOG = os.path.join(ROOT, "certify.log")
def log(s):
    with open(LOG, "a") as f: f.write(s + "\n")
    print(s, flush=True)
def pairs(amin, amax):
    for a in range(amin, amax + 1):
        for b in range(2, a):
            if gcd(a, b) == 1 and b*b + a*b < a*a + a + b: yield a, b
TEMPLATE = """import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_{a}_{b} : (rcnf {a} {b}).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_{a}_{b}.lrat") (by native_decide)

/-- `R₃({a}x + {b}y = {b}z) = {N}`. -/
theorem rado3_{a}_{b} :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good {a} {b} {N} c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good {a} {b} ({N} - 1) c) := by
  have hN : N3 {a} {b} = {N} := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat {a} {b} (by norm_num) (by norm_num) rcnf_unsat_{a}_{b},
    rado3_lower {a} {b} (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
"""
def run(a, b):
    N = a**3 + a**2 + (2*b + 1)*a + 1
    lean = os.path.join(ROOT, f"Radolean/Certs/R_{a}_{b}.lean")
    done = os.path.join(ROOT, f"certs/r_{a}_{b}.ok")
    if os.path.exists(done): return
    cnf = os.path.join(ROOT, f"certs/r_{a}_{b}.cnf"); lrat = os.path.join(ROOT, f"certs/r_{a}_{b}.lrat")
    t0 = time.time()
    subprocess.run(["nice", "-n", "10", os.path.join(ROOT, ".lake/build/bin/gencnf"), str(a), str(b), cnf], check=True)
    r = subprocess.run(["nice", "-n", "10", CAD, "-q", "--lrat=true", "--binary=false", cnf, lrat])
    if r.returncode != 20:
        log(f"a={a} b={b} N={N}: cadical exit {r.returncode} (NOT UNSAT)"); return
    t1 = time.time(); sz = os.path.getsize(lrat)
    open(lean, "w").write(TEMPLATE.format(a=a, b=b, N=N))
    r = subprocess.run(["nice", "-n", "10", "lake", "env", "lean", lean], cwd=ROOT, capture_output=True, text=True, timeout=7200)
    t2 = time.time()
    ok = r.returncode == 0 and "error" not in (r.stdout + r.stderr)
    log(f"a={a} b={b} N={N}: lrat {sz/1e6:.1f}MB sat {t1-t0:.0f}s lean {t2-t1:.0f}s -> {'VERIFIED' if ok else 'FAILED: ' + (r.stdout + r.stderr)[:300]}")
    if ok:
        open(done, "w").write("ok\n"); os.remove(cnf)
if __name__ == "__main__":
    for a, b in pairs(int(sys.argv[1]), int(sys.argv[2])): run(a, b)
