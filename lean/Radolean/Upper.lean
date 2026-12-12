import Mathlib
import Radolean.Lower
import Radolean.CNFDef

/-!
# Upper bounds for R₃(ax + by = bz) via the Line Lemma restriction

Any good colouring of `[1, N]` (`N = N3 a b`) restricts to the finite set
`E = b·[1, M] ∪ {1 + a j : 0 ≤ j ≤ M + 2b}` with `M = a² + a + 1`.
`rcnf a b` is the CNF stating that a 3-colouring of `E` has no monochromatic solution
inside `E`. `rcnf_sat` shows a good colouring of `[1, N]` satisfies it, so an UNSAT
certificate for `rcnf a b` (checked by Lean's verified LRAT checker) proves that
every 3-colouring of `[1, N]` has a monochromatic solution.
-/

open Std.Sat

namespace Rado

lemma elems_bounds {a b t : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) (ht : t ∈ elems a b) :
    1 ≤ t ∧ t ≤ N3 a b := by
  simp only [elems, List.mem_append, List.mem_map, List.mem_range] at ht
  rcases ht with ⟨u, hu, rfl⟩ | ⟨j, hj, rfl⟩
  · refine ⟨by nlinarith, ?_⟩
    unfold Mv at hu; unfold N3
    have h1 : b * (u + 1) ≤ b * (a ^ 2 + a + 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : b * (a ^ 2 + a + 1) ≤ a * (a ^ 2 + a + 1) := Nat.mul_le_mul_right _ hab
    nlinarith
  · refine ⟨by omega, ?_⟩
    unfold Mv at hj; unfold N3
    have : a * j ≤ a * (a ^ 2 + a + 1 + 2 * b) := Nat.mul_le_mul_left _ (by omega)
    nlinarith

lemma inE_mem {a b z : ℕ} (h : inE a b z = true) : z ∈ elems a b := by
  simp only [inE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  simp only [elems, List.mem_append, List.mem_map, List.mem_range]
  rcases h with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
  · left
    refine ⟨z / b - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel h2]
    exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h1)
  · right
    refine ⟨(z - 1) / a, by omega, ?_⟩
    have := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h2)
    omega

lemma mem_triples {a b x y z : ℕ} (h : (x, y, z) ∈ triples a b) :
    x ∈ elems a b ∧ y ∈ elems a b ∧ z ∈ elems a b ∧ x % b = 0 ∧ z = y + a * (x / b) := by
  simp only [triples, List.mem_flatMap] at h
  obtain ⟨x', hx', hmem⟩ := h
  split_ifs at hmem with hxb
  · simp only [List.mem_filterMap] at hmem
    obtain ⟨y', hy', hsome⟩ := hmem
    split_ifs at hsome with hz
    · simp only [Option.some.injEq, Prod.mk.injEq] at hsome
      obtain ⟨rfl, rfl, rfl⟩ := hsome
      exact ⟨hx', hy', inE_mem hz, hxb, rfl⟩
  · simp at hmem

/-- The assignment induced by a colouring. -/
def asg (c : ℕ → ℕ) (v : ℕ) : Bool := decide (c (v / 3) = v % 3)

lemma eval_ofLiterals (f : ℕ → Bool) (l : List (ℕ × Bool)) :
    (CNF.Clause.ofLiterals l).eval f = l.any (fun p => f p.1 == p.2) := by
  simp [CNF.Clause.eval, CNF.Clause.literals_ofLiterals]

lemma tri_true (c : ℕ → ℕ) (x y z k : ℕ) (hk : k < 3) (hn : ¬(c x = c y ∧ c y = c z)) :
    (tri x y z k).any (fun p => asg c p.1 == p.2) = true := by
  have h1 : (3 * x + k) / 3 = x := by omega
  have h2 : (3 * x + k) % 3 = k := by omega
  have h3 : (3 * y + k) / 3 = y := by omega
  have h4 : (3 * y + k) % 3 = k := by omega
  have h5 : (3 * z + k) / 3 = z := by omega
  have h6 : (3 * z + k) % 3 = k := by omega
  simp only [tri, List.any_cons, List.any_nil, asg, h1, h2, h3, h4, h5, h6]
  by_contra hcon
  simp only [Bool.or_false, Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not, not_or,
    not_not] at hcon
  exact hn ⟨hcon.1.trans hcon.2.1.symm, hcon.2.1.trans hcon.2.2.symm⟩

theorem rcnf_sat (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) (c : ℕ → ℕ) (hc : ∀ t, c t < 3)
    (hg : Good a b (N3 a b) c) : (rcnf a b).eval (asg c) = true := by
  simp only [rcnf, CNF.eval, List.all_toArray, List.all_map, List.all_eq_true, Function.comp_apply,
    eval_ofLiterals]
  intro cl hcl
  simp only [clauses, List.mem_append, List.mem_map, List.mem_flatMap] at hcl
  rcases hcl with ⟨t, -, rfl⟩ | ⟨⟨x, y, z⟩, hp, hcl⟩
  · have := hc t
    simp only [cover, List.any_cons, List.any_nil, asg]
    have e0 : (3 * t) / 3 = t := by omega
    have e1 : (3 * t + 1) / 3 = t := by omega
    have e2 : (3 * t + 2) / 3 = t := by omega
    simp only [e0, e1, e2]
    rcases (by omega : c t = 0 ∨ c t = 1 ∨ c t = 2) with h | h | h <;> simp [h]
  · obtain ⟨hx, hy, hz, hxb, rfl⟩ := mem_triples hp
    obtain ⟨hx1, hxN⟩ := elems_bounds hb hab hx
    obtain ⟨hy1, hyN⟩ := elems_bounds hb hab hy
    obtain ⟨hz1, hzN⟩ := elems_bounds hb hab hz
    have heq : a * x + b * y = b * (y + a * (x / b)) := by
      have : x = b * (x / b) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hxb)).symm
      conv_lhs => rw [this]
      ring
    have hn := hg x y (y + a * (x / b)) hx1 hy1 hz1 hxN hyN hzN heq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · exact tri_true c _ _ _ 0 (by norm_num) hn
    · exact tri_true c _ _ _ 1 (by norm_num) hn
    · exact tri_true c _ _ _ 2 (by norm_num) hn

/-- An UNSAT certificate for `rcnf a b` gives the upper bound `R₃ ≤ N3 a b`. -/
theorem upper_of_unsat (a b : ℕ) (hb : 1 ≤ b) (hab : b ≤ a) (h : (rcnf a b).Unsat)
    (c : ℕ → ℕ) (hc : ∀ t, c t < 3) : ¬ Good a b (N3 a b) c := fun hg => by
  have := rcnf_sat a b hb hab c hc hg
  rw [h] at this
  exact Bool.false_ne_true this

end Rado
