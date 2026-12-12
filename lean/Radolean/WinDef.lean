import Std.Sat.CNF
import Std.Tactic.BVDecide

/-!
# CNF for the window light lemma

Positions `0..T` carry `f`, distances `1..T` carry `ψ`. Variables:
* `fv j k = 3 j + k`: `f j = k`;
* `pv T u k = 3 (T + 1) + 3 u + k`: `ψ u = k`;
* `yv T c k j = 6 (T + 1) + 8 j + 4 c + k`: at least `k` of the positions `m, …, m + j - 1` have colour `c`
  (a sequential counter, `c ∈ {0, 1}`, `k ∈ {1, 2, 3}`).

The formula says: `f`, `ψ` take some colour everywhere; no `i < j ≤ T` has `f i = f j = ψ (j - i)`;
`ψ ≠ 2` on `[1, D - 1]`, `ψ D = 2`, and `ψ` takes both colours `0` and `1` on `[1, D - 1]`;
both colours `0` and `1` occur at least three times among `f m, …, f (T - m)`.
-/

open Std.Sat

namespace Rado.Win

/-- Number of interior positions `m, …, T - m`. -/
def nI (T m : Nat) : Nat := T + 1 - 2 * m

def fv (j k : Nat) : Nat := 3 * j + k
def pv (T u k : Nat) : Nat := 3 * (T + 1) + 3 * u + k
def yv (T c k j : Nat) : Nat := 6 * (T + 1) + 8 * j + 4 * c + k

def coverF (j : Nat) : List (Nat × Bool) := [(fv j 0, true), (fv j 1, true), (fv j 2, true)]
def coverP (T u : Nat) : List (Nat × Bool) := [(pv T u 0, true), (pv T u 1, true), (pv T u 2, true)]
def blockP (T i j k : Nat) : List (Nat × Bool) :=
  [(fv i k, false), (fv j k, false), (pv T (j - i) k, false)]

def pairs (T : Nat) : List (Nat × Nat) :=
  (List.range (T + 1)).flatMap fun j => (List.range j).map fun i => (i, j)

def step (T m c j : Nat) : List (List (Nat × Bool)) :=
  [[(yv T c 1 (j + 1), false), (yv T c 1 j, true), (fv (m + j) c, true)],
   [(yv T c 2 (j + 1), false), (yv T c 2 j, true), (fv (m + j) c, true)],
   [(yv T c 2 (j + 1), false), (yv T c 2 j, true), (yv T c 1 j, true)],
   [(yv T c 3 (j + 1), false), (yv T c 3 j, true), (fv (m + j) c, true)],
   [(yv T c 3 (j + 1), false), (yv T c 3 j, true), (yv T c 2 j, true)]]

def counter (T m c : Nat) : List (List (Nat × Bool)) :=
  [[(yv T c 1 0, false)], [(yv T c 2 0, false)], [(yv T c 3 0, false)], [(yv T c 3 (nI T m), true)]] ++
    (List.range (nI T m)).flatMap (step T m c)

def psiD (T D : Nat) : List (List (Nat × Bool)) :=
  [[(pv T D 2, true)],
   (List.range (D - 1)).map (fun u => (pv T (u + 1) 0, true)),
   (List.range (D - 1)).map (fun u => (pv T (u + 1) 1, true))] ++
  (List.range (D - 1)).map (fun u => [(pv T (u + 1) 2, false)])

def clauses (D T m : Nat) : List (List (Nat × Bool)) :=
  (List.range (T + 1)).map coverF ++
  (List.range T).map (fun u => coverP T (u + 1)) ++
  (pairs T).flatMap (fun p => [blockP T p.1 p.2 0, blockP T p.1 p.2 1, blockP T p.1 p.2 2]) ++
  psiD T D ++ counter T m 0 ++ counter T m 1

def wcnf (D T m : Nat) : CNF Nat := ⟨((clauses D T m).map CNF.Clause.ofLiterals).toArray⟩

end Rado.Win
