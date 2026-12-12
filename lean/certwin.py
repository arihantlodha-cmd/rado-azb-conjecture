#!/usr/bin/env python3
"""Lean-certify the window light lemma for D in [lo, hi]: Lean exe writes wcnf D T m, CaDiCaL LRAT, Lean checks."""
import os, subprocess, sys, time
ROOT = os.path.expanduser("~/open-problem-hunt/radolean")
CAD = os.path.expanduser("~/.elan/toolchains/leanprover--lean4---v4.36.0/bin/cadical")
LOG = os.path.join(ROOT, "certwin.log")
def params(D):
    if D == 3: return 44, 4
    if D <= 13: return 44, 2
    return 3*D + 4, 2
def log(s):
    with open(LOG, "a") as f: f.write(s + "\n")
    print(s, flush=True)
TEMPLATE = """import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_{D} : (wcnf {D} {T} {m}).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_{D}.lrat") (by native_decide)

/-- Window light lemma for `D = {D}` on `[0, {T}]`: one of the colours `0, 1` occurs at most twice among
`f {m}, …, f ({T} - {m})`. -/
theorem window_{D} (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ {T} → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < {D} → P u ≠ 2) (hD2 : P {D} = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < {D} ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < {D} ∧ P u = 1) :
    cnt F {m} 0 (nI {T} {m}) ≤ 2 ∨ cnt F {m} 1 (nI {T} {m}) ≤ 2 :=
  window_of_unsat {D} {T} {m} wcnf_unsat_{D} F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
"""
def run(D):
    T, m = params(D)
    done = os.path.join(ROOT, f"certs_win/w_{D}.ok")
    if os.path.exists(done): return
    cnf = os.path.join(ROOT, f"certs_win/w_{D}.cnf"); lrat = os.path.join(ROOT, f"certs_win/w_{D}.lrat")
    lean = os.path.join(ROOT, f"Radolean/CertsWin/W_{D}.lean")
    t0 = time.time()
    subprocess.run([os.path.join(ROOT, ".lake/build/bin/gencnfwin"), str(D), str(T), str(m), cnf], check=True)
    r = subprocess.run(["nice", "-n", "10", CAD, "-q", "--lrat=true", "--binary=false", cnf, lrat])
    if r.returncode != 20:
        log(f"D={D} T={T} m={m}: cadical exit {r.returncode} (NOT UNSAT)"); return
    t1 = time.time(); sz = os.path.getsize(lrat)
    open(lean, "w").write(TEMPLATE.format(D=D, T=T, m=m))
    r = subprocess.run(["nice", "-n", "10", "lake", "env", "lean", lean], cwd=ROOT, capture_output=True, text=True, timeout=14400)
    t2 = time.time()
    out = r.stdout + r.stderr
    ok = r.returncode == 0 and "error" not in out
    log(f"D={D} T={T} m={m}: lrat {sz/1e6:.1f}MB sat {t1-t0:.0f}s lean {t2-t1:.0f}s -> {'VERIFIED' if ok else 'FAILED: ' + out[:300]}")
    if ok:
        open(done, "w").write("ok\n"); os.remove(cnf)
        subprocess.run(["gzip", "-f", lrat])
if __name__ == "__main__":
    for D in range(int(sys.argv[1]), int(sys.argv[2]) + 1): run(D)
