# radolean

Lean 4 (Mathlib v4.36.0) formalisation for the 3-colour Rado numbers of ax + by = bz
(Ahmed, Zaman and Bright, arXiv:2505.12085, Conjecture 1.1 and the b = 2 formula).

* `Radolean/Lower.lean`: `Rado.rado3_lower`. For every coprime a > b >= 2 with b^2 + ab < a^2 + a + b there is a
  3-colouring of [1, N-1], N = a^3 + a^2 + (2b+1)a + 1, with no monochromatic solution. Standard axioms only.
* `Radolean/CNFDef.lean`: the CNF `rcnf a b` for the restricted instance on
  E(a,b) = {b u : 1 <= u <= a^2+a+1} ∪ {1 + a j : 0 <= j <= a^2+a+1+2b} (imports only Std).
* `Radolean/Upper.lean`: `Rado.upper_of_unsat`. If `rcnf a b` is unsatisfiable, every 3-colouring of [1, N]
  has a monochromatic solution. Proved uniformly in a and b.
* `Radolean/Certs/R_a_b.lean`: `Rado.rado3_a_b`, the exact value R3 = N for the pair (a,b). The upper bound
  checks a CaDiCaL LRAT certificate with `Std.Tactic.BVDecide.Reflect.verifyCert` under `native_decide`.
  So these theorems also depend on `Lean.ofReduceBool`, the same trust model as `bv_decide`.

Pipeline: `certify.py amin amax` runs `gencnf` (the CNF exactly as Lean defines it, in DIMACS),
then the bundled `cadical --lrat`, then Lean on the generated module. Log: `certify.log`.
Certificates are kept gzipped in `certs/`; `./recheck.sh` (or `./recheck.sh a b`) re-runs Lean on them.
(5,2) is the one admissible pair with a >= 4 where N is not the Rado number; the CNF is satisfiable there.

## The window lemma (Lemma 17 of the paper on ax + by = bz)

* `Radolean/WinDef.lean`: the CNF `Rado.Win.wcnf D T m` (imports only Std). It says that `f` on `[0, T]` and `psi`
  on `[1, T]` have no `i < j` with `f i = f j = psi (j - i)`, that `psi` takes both colours 0 and 1 on `[1, D-1]` and
  colour 2 at `D`, and that colours 0 and 1 each occur at least three times among `f m, ..., f (T - m)`.
* `Radolean/Window.lean`: `wcnf_sat`, proved uniformly in `D`, `T`, `m`: a counterexample satisfies `wcnf D T m`.
  Hence `window_of_unsat`.
* `Radolean/CertsWin/W_D.lean` for `3 <= D <= 46`: `Rado.Win.window_D`, the window lemma for that `D`
  (`(T, m) = (44, 4)` for `D = 3`, `(44, 2)` for `D <= 13`, `(3D + 4, 2)` otherwise), from a CaDiCaL LRAT certificate.
* Pipeline: `certwin.py lo hi` runs `gencnfwin` (GenCnfWin.lean), CaDiCaL and Lean. Log: `certwin.log`.

## The equation a x + a y = b z

* `Radolean/EvenLift.lean`: for `a = 2^e a'` with `a'` odd and `gcd(a, b) = 1`, any good 2-colouring of
  `[1, M - 1]` lifts to a good 3-colouring of `[1, 2^e a'^2 M - 1]` (`lift_good`). So
  `R₃ ≥ 2^e a'^2 R₂`, which is `a³b / 2^e` when `a < b < 2a`. General proof, standard axioms only.
* `Radolean/CNFSum.lean`: the upper-bound CNF restricted to multiples of `a` or `b` in `[1, N]`.
* `Radolean/UpperSum.lean`: a good colouring of `[1, N]` satisfies that CNF (`scnf_sat`), plus an
  executable goodness check `checkGood` with soundness proof `good_of_check`.
* `GenCnfSum.lean` (`lake exe gencnfsum a b N out.cnf`) and `certsum.py a b ...`: produce the LRAT,
  write `Radolean/CertsSum/S_a_b.lean` and check it. Each file proves the exact value
  `R₃(a x + a y = b z) = a³ b / 2^e` (upper bound by LRAT, lower bound by `lift_good` with an embedded
  2-colouring). Log in `certsum.log`.
* `Radolean/ResLift.lean`: residue lifting (`rlift_good`). Every solution has `x + y + z ≡ 0 (mod a + b)`; for
  `q ∣ a + b` with `3 ∤ q`, colouring the nonzero residues mod `q` by thirds and the multiples of `q` by a good
  2-colouring gives `R₃ ≥ q R₂`. For `a` a power of two and `3 ∤ a + b` this is `R₃ ≥ ab(a + b)`.
* `Radolean/ClassLift.lean`: two-level lifting (`clift_good`) for `3 q ∣ a + b`, `3 ∤ q`: `R₃ ≥ q T`, where `T` is the
  least 2-colour number of the equation restricted to one residue class mod 3 (`ClassGood`).
* `Radolean/DLift.lean`: the variant (`dlift_good`) for `3 q ∣ a + b`, `3 ∣ q`, `q` odd: `R₃ ≥ q T`. Non-multiples of `q`
  are coloured by `x mod q`, `⌊x / q⌋` and whether `2 (x mod q) > q`.
* `Radolean/CNFSum3.lean`, `Radolean/UpperSum3.lean`: the upper-bound CNF restricted to multiples of `a`, `b` or `m`.
* `Radolean/UpperClass.lean`: `ClassGood` from an executable check of a 6-colouring.
* `certres.py a b ...` (residue lower bound) `certclass.py a b q ...` (two-level lower bound) and `certD.py a b q m ...` (Theorem D lower bound,
  upper bound on multiples of `a`, `b` or `m`) write
  `Radolean/CertsSum/S_a_b.lean` like `certsum.py`. All three log to `certsum.log`.
* The three general theorems use only `propext`, `Classical.choice`, `Quot.sound`. The per-pair exact values also
  rely on `native_decide` (LRAT check and the colouring checks).

## The three-points lemma, the stretch lemma and Theorem 18 (small D)

* `Radolean/ThreePoints.lean`: Lemma 14 (`Rado.Three.three_points`).
* `Radolean/SmallD.lean`: the counting part of Theorem 18 (`Rado.Small.no_small_D`), and `hW_of_window`, which turns
  `WindowStatement D T0 m` (the statement of `window_D` in `CertsWin/W_D.lean`) into the window bound for every window.
* `Radolean/Stretch.lean`: Lemma 12 (`Rado.Stretch.stretch`, and `gap` for `D <= 2a + 4`), and Theorem 18 from
  (P), (G) and the window lemma (`Rado.Stretch.no_small_D_full`).
* All of these use only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
* `Radolean/SmallGlue4.lean`: the composition with the certificate for `D = 4` (needs `certs_win/w_4.lrat`;
  not imported by `Radolean.lean`).
