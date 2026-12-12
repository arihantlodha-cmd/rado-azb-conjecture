import Mathlib
import Radolean.WinDef
import Radolean.Upper

/-!
# The window light lemma from an UNSAT certificate

`wcnf_sat`: a pair `(f, ψ)` on `[0, T]` with no `i < j ≤ T`, `f i = f j = ψ (j - i)`, with `ψ` taking exactly the
colours `0, 1` on `[1, D - 1]` and `ψ D = 2`, in which both colours `0` and `1` occur at least three times among
`f m, …, f (T - m)`, gives a satisfying assignment of `wcnf D T m`. Hence an LRAT certificate for `wcnf D T m`
proves that one of the colours `0, 1` occurs at most twice there (`window_of_unsat`).
-/

open Std.Sat

namespace Rado.Win

/-- Number of `i < j` with `F (m + i) = c`. -/
def cnt (F : ℕ → ℕ) (m c j : ℕ) : ℕ := ((List.range j).filter (fun i => F (m + i) = c)).length

lemma cnt_zero (F : ℕ → ℕ) (m c : ℕ) : cnt F m c 0 = 0 := by simp [cnt]

lemma cnt_succ (F : ℕ → ℕ) (m c j : ℕ) :
    cnt F m c (j + 1) = cnt F m c j + if F (m + j) = c then 1 else 0 := by
  simp only [cnt, List.range_succ, List.filter_append, List.length_append]
  by_cases h : F (m + j) = c <;> simp [h]

/-- The assignment induced by `F`, `P` (and the counters). -/
def asg (T m : ℕ) (F P : ℕ → ℕ) (v : ℕ) : Bool :=
  if v < 3 * (T + 1) then decide (F (v / 3) = v % 3)
  else if v < 6 * (T + 1) then decide (P ((v - 3 * (T + 1)) / 3) = (v - 3 * (T + 1)) % 3)
  else decide ((v - 6 * (T + 1)) % 4 ≤ cnt F m ((v - 6 * (T + 1)) % 8 / 4) ((v - 6 * (T + 1)) / 8))

lemma asg_f {T m j k : ℕ} (F P : ℕ → ℕ) (hj : j ≤ T) (hk : k < 3) :
    asg T m F P (fv j k) = decide (F j = k) := by
  have h1 : 3 * j + k < 3 * (T + 1) := by omega
  have h2 : (3 * j + k) / 3 = j := by omega
  have h3 : (3 * j + k) % 3 = k := by omega
  simp [asg, fv, h1, h2, h3]

lemma asg_p {T m u k : ℕ} (F P : ℕ → ℕ) (hu : u ≤ T) (hk : k < 3) :
    asg T m F P (pv T u k) = decide (P u = k) := by
  have h1 : ¬ 3 * (T + 1) + 3 * u + k < 3 * (T + 1) := by omega
  have h2 : 3 * (T + 1) + 3 * u + k < 6 * (T + 1) := by omega
  have h3 : (3 * (T + 1) + 3 * u + k - 3 * (T + 1)) / 3 = u := by omega
  have h4 : (3 * (T + 1) + 3 * u + k - 3 * (T + 1)) % 3 = k := by omega
  simp [asg, pv, h1, h2, h3, h4]

lemma asg_y {T m c k j : ℕ} (F P : ℕ → ℕ) (hc : c < 2) (hk : k < 4) :
    asg T m F P (yv T c k j) = decide (k ≤ cnt F m c j) := by
  have h1 : ¬ 6 * (T + 1) + 8 * j + 4 * c + k < 3 * (T + 1) := by omega
  have h2 : ¬ 6 * (T + 1) + 8 * j + 4 * c + k < 6 * (T + 1) := by omega
  have h3 : (6 * (T + 1) + 8 * j + 4 * c + k - 6 * (T + 1)) % 4 = k := by omega
  have h4 : (6 * (T + 1) + 8 * j + 4 * c + k - 6 * (T + 1)) % 8 / 4 = c := by omega
  have h5 : (6 * (T + 1) + 8 * j + 4 * c + k - 6 * (T + 1)) / 8 = j := by omega
  simp only [asg, yv, h1, h2, h3, h4, h5, ite_false]

/-- Truth of a clause under `asg`. -/
abbrev holds (T m : ℕ) (F P : ℕ → ℕ) (cl : List (ℕ × Bool)) : Prop :=
  cl.any (fun p => asg T m F P p.1 == p.2) = true

lemma step_ok {T m c j : ℕ} (F P : ℕ → ℕ) (hc : c < 2) (hj : m + j ≤ T) :
    ∀ cl ∈ step T m c j, holds T m F P cl := by
  intro cl hcl
  have hs := cnt_succ F m c j
  simp only [step, List.mem_cons, List.mem_nil_iff, or_false] at hcl
  rcases hcl with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [holds, List.any_cons, List.any_nil, Bool.or_false, asg_y F P hc (by norm_num : (1:ℕ) < 4),
      asg_y F P hc (by norm_num : (2:ℕ) < 4), asg_y F P hc (by norm_num : (3:ℕ) < 4),
      asg_f F P hj (by omega : c < 3), Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not,
      decide_eq_true_eq]
    by_cases h : F (m + j) = c <;> simp only [h, ite_true, ite_false] at hs <;> omega

lemma counter_ok {T m c : ℕ} (F P : ℕ → ℕ) (hc : c < 2) (hm : 2 * m ≤ T + 1)
    (h3 : 3 ≤ cnt F m c (nI T m)) : ∀ cl ∈ counter T m c, holds T m F P cl := by
  intro cl hcl
  simp only [counter, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.mem_flatMap, List.mem_range] at hcl
  rcases hcl with (rfl | rfl | rfl | rfl) | ⟨j, hj, hcl⟩
  · simp [holds, asg_y F P hc (by norm_num : (1:ℕ) < 4), cnt_zero]
  · simp [holds, asg_y F P hc (by norm_num : (2:ℕ) < 4), cnt_zero]
  · simp [holds, asg_y F P hc (by norm_num : (3:ℕ) < 4), cnt_zero]
  · simp [holds, asg_y F P hc (by norm_num : (3:ℕ) < 4), h3]
  · exact step_ok F P hc (by unfold nI at hj; omega) cl hcl

theorem wcnf_sat (D T m : ℕ) (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ T → ¬ (F i = F j ∧ F j = P (j - i)))
    (hDT : D ≤ T) (hlt : ∀ u, 1 ≤ u → u < D → P u ≠ 2) (hD2 : P D = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ P u = 1)
    (hm : 2 * m ≤ T + 1) (c0 : 3 ≤ cnt F m 0 (nI T m)) (c1 : 3 ≤ cnt F m 1 (nI T m)) :
    (wcnf D T m).eval (asg T m F P) = true := by
  simp only [wcnf, CNF.eval, List.all_toArray, List.all_map, List.all_eq_true, Function.comp_apply,
    Rado.eval_ofLiterals]
  intro cl hcl
  simp only [clauses, List.mem_append] at hcl
  rcases hcl with ((((hc | hc) | hc) | hc) | hc) | hc
  · -- covering clauses for f
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨j, hj, rfl⟩ := hc
    have := hF j
    simp only [coverF, List.any_cons, List.any_nil, asg_f F P (by omega : j ≤ T) (by norm_num : (0:ℕ) < 3),
      asg_f F P (by omega : j ≤ T) (by norm_num : (1:ℕ) < 3), asg_f F P (by omega : j ≤ T) (by norm_num : (2:ℕ) < 3)]
    rcases (by omega : F j = 0 ∨ F j = 1 ∨ F j = 2) with h | h | h <;> simp [h]
  · -- covering clauses for ψ
    simp only [List.mem_map, List.mem_range] at hc
    obtain ⟨u, hu, rfl⟩ := hc
    have := hP (u + 1)
    simp only [coverP, List.any_cons, List.any_nil, asg_p F P (by omega : u + 1 ≤ T) (by norm_num : (0:ℕ) < 3),
      asg_p F P (by omega : u + 1 ≤ T) (by norm_num : (1:ℕ) < 3),
      asg_p F P (by omega : u + 1 ≤ T) (by norm_num : (2:ℕ) < 3)]
    rcases (by omega : P (u + 1) = 0 ∨ P (u + 1) = 1 ∨ P (u + 1) = 2) with h | h | h <;> simp [h]
  · -- blocking clauses (P)
    simp only [List.mem_flatMap, pairs, List.mem_map, List.mem_range] at hc
    obtain ⟨⟨i, j⟩, ⟨j', hj', i', hi', hij⟩, hc⟩ := hc
    simp only [Prod.mk.injEq] at hij
    obtain ⟨rfl, rfl⟩ := hij
    have hn := hg i' j' hi' (by omega)
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hc
    rcases hc with rfl | rfl | rfl <;>
    · simp only [blockP, List.any_cons, List.any_nil, Bool.or_false,
        asg_f F P (by omega : i' ≤ T) (by norm_num : (0:ℕ) < 3), asg_f F P (by omega : j' ≤ T) (by norm_num : (0:ℕ) < 3),
        asg_f F P (by omega : i' ≤ T) (by norm_num : (1:ℕ) < 3), asg_f F P (by omega : j' ≤ T) (by norm_num : (1:ℕ) < 3),
        asg_f F P (by omega : i' ≤ T) (by norm_num : (2:ℕ) < 3), asg_f F P (by omega : j' ≤ T) (by norm_num : (2:ℕ) < 3),
        asg_p F P (by omega : j' - i' ≤ T) (by norm_num : (0:ℕ) < 3),
        asg_p F P (by omega : j' - i' ≤ T) (by norm_num : (1:ℕ) < 3),
        asg_p F P (by omega : j' - i' ≤ T) (by norm_num : (2:ℕ) < 3),
        Bool.or_eq_true, beq_iff_eq, decide_eq_false_iff_not]
      by_contra hcon
      push Not at hcon
      exact hn ⟨hcon.1.trans hcon.2.1.symm, hcon.2.1.trans hcon.2.2.symm⟩
  · -- conditions on ψ([1, D])
    simp only [psiD, List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_map,
      List.mem_range] at hc
    rcases hc with (rfl | rfl | rfl) | ⟨u, hu, rfl⟩
    · simp [asg_p F P hDT (by norm_num : (2:ℕ) < 3), hD2]
    · obtain ⟨u, hu1, huD, hu0⟩ := h0
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply]
      exact ⟨u - 1, by omega, by
        rw [show u - 1 + 1 = u by omega, asg_p F P (by omega) (by norm_num)]; simp [hu0]⟩
    · obtain ⟨u, hu1, huD, hu0⟩ := h1
      simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_apply]
      exact ⟨u - 1, by omega, by
        rw [show u - 1 + 1 = u by omega, asg_p F P (by omega) (by norm_num)]; simp [hu0]⟩
    · have := hlt (u + 1) (by omega) (by omega)
      simp [asg_p F P (by omega : u + 1 ≤ T) (by norm_num : (2:ℕ) < 3), this]
  · exact counter_ok F P (by norm_num) hm c0 cl hc
  · exact counter_ok F P (by norm_num) hm c1 cl hc

/-- An UNSAT certificate for `wcnf D T m` proves the window light lemma for `(D, T, m)`. -/
theorem window_of_unsat (D T m : ℕ) (h : (wcnf D T m).Unsat) (F P : ℕ → ℕ) (hF : ∀ j, F j < 3)
    (hP : ∀ u, P u < 3) (hg : ∀ i j, i < j → j ≤ T → ¬ (F i = F j ∧ F j = P (j - i)))
    (hDT : D ≤ T) (hlt : ∀ u, 1 ≤ u → u < D → P u ≠ 2) (hD2 : P D = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ P u = 1) (hm : 2 * m ≤ T + 1) :
    cnt F m 0 (nI T m) ≤ 2 ∨ cnt F m 1 (nI T m) ≤ 2 := by
  by_contra hcon
  push Not at hcon
  have := wcnf_sat D T m F P hF hP hg hDT hlt hD2 h0 h1 hm hcon.1 hcon.2
  rw [h] at this
  exact Bool.false_ne_true this

end Rado.Win
