import Std.Sat.CNF
import Std.Tactic.BVDecide

/-! CNF for the Line Lemma restriction (no Mathlib, so it can be run/compiled cheaply). -/

open Std.Sat

namespace Rado

/-- `M = a² + a + 1`, the 2-colour Rado number. -/
def Mv (a : Nat) : Nat := a ^ 2 + a + 1

/-- The restricted element set: `b·[1, M]` and line 1 `{1 + a j : j ≤ M + 2b}`. -/
def elems (a b : Nat) : List Nat :=
  (List.range (Mv a)).map (fun u => b * (u + 1)) ++
    (List.range (Mv a + 2 * b + 1)).map (fun j => 1 + a * j)

/-- Arithmetic membership test for `elems a b` (only the direction `inE → ∈` is needed). -/
def inE (a b z : Nat) : Bool :=
  (z % b == 0 && 1 ≤ z / b && z / b ≤ Mv a) || (1 ≤ z && (z - 1) % a == 0 && (z - 1) / a ≤ Mv a + 2 * b)

/-- Solutions `(x, y, z)` of `a x + b y = b z` with all three in `elems a b`. -/
def triples (a b : Nat) : List (Nat × Nat × Nat) :=
  let E := elems a b
  E.flatMap fun x =>
    if x % b = 0 then
      E.filterMap fun y => if inE a b (y + a * (x / b)) then some (x, y, y + a * (x / b)) else none
    else []

/-- Variable `3 t + k` means "element `t` has colour `k`". -/
def cover (t : Nat) : List (Nat × Bool) := [(3 * t, true), (3 * t + 1, true), (3 * t + 2, true)]

def tri (x y z k : Nat) : List (Nat × Bool) := [(3 * x + k, false), (3 * y + k, false), (3 * z + k, false)]

def clauses (a b : Nat) : List (List (Nat × Bool)) :=
  (elems a b).map cover ++ (triples a b).flatMap fun p => [tri p.1 p.2.1 p.2.2 0,
    tri p.1 p.2.1 p.2.2 1, tri p.1 p.2.1 p.2.2 2]

def rcnf (a b : Nat) : CNF Nat := ⟨((clauses a b).map CNF.Clause.ofLiterals).toArray⟩

end Rado
