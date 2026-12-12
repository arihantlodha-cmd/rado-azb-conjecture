import Mathlib

/-!
# The three-points lemma

`f : ℕ → Fin 3` on positions `0..T`, `ψ : ℕ → Fin 3` on distances, with no `i < j ≤ T` such that
`f i = f j = ψ (j - i)`. If both colours other than `ℓ` occur as values of `ψ` in `[1, d]`, and
`p < q < r ≤ T` all have colour `ℓ`, then `T + 1 ≤ 3 d + 9 n + (r - p)` where `n` is the number of
positions in `[0, T]` of colour `ℓ`.
-/

namespace Rado.Three

open Finset

/-- A set with no two elements at distance `u` has at most `(N + u) / 2` elements in `[0, N)`. -/
lemma sparse (g : ℕ → Prop) [DecidablePred g] (N u : ℕ)
    (h : ∀ x, x + u < N → ¬ (g x ∧ g (x + u))) :
    2 * ((range N).filter g).card ≤ N + u := by
  set B := (range N).filter g with hB
  have hdisj : Disjoint B (B.image (· + u)) := by
    rw [Finset.disjoint_left]
    intro y hyB hyI
    rw [Finset.mem_image] at hyI
    obtain ⟨x, hxB, rfl⟩ := hyI
    simp only [hB, Finset.mem_filter, Finset.mem_range] at hyB hxB
    exact h x hyB.1 ⟨hxB.2, hyB.2⟩
  have hsub : B ∪ B.image (· + u) ⊆ range (N + u) := by
    intro y hy
    rw [Finset.mem_union, Finset.mem_image] at hy
    simp only [Finset.mem_range]
    rcases hy with hy | ⟨x, hx, rfl⟩
    · simp only [hB, Finset.mem_filter, Finset.mem_range] at hy; omega
    · simp only [hB, Finset.mem_filter, Finset.mem_range] at hx; omega
  have hinj : (B.image (· + u)).card = B.card :=
    Finset.card_image_of_injective _ (add_left_injective u)
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hinj, Finset.card_range] at this
  omega

/-- Shifting a filter by `δ` into a longer range does not increase the count. -/
lemma card_shift_le (P : ℕ → Prop) [DecidablePred P] (N δ M : ℕ) (h : N + δ ≤ M) :
    ((range N).filter (fun x => P (x + δ))).card ≤ ((range M).filter P).card := by
  apply Finset.card_le_card_of_injOn (· + δ)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    exact ⟨by omega, hx.2⟩
  · intro x _ y _ hxy
    simpa using hxy

lemma third_colour (ℓ γ : Fin 3) (h : γ ≠ ℓ) :
    ∃ γ' : Fin 3, γ' ≠ ℓ ∧ γ' ≠ γ ∧ ∀ c : Fin 3, c = ℓ ∨ c = γ ∨ c = γ' := by
  revert h; revert γ ℓ; decide

lemma pigeon3 (ℓ a b c : Fin 3) (ha : a ≠ ℓ) (hb : b ≠ ℓ) (hc : c ≠ ℓ) : a = b ∨ b = c ∨ a = c := by
  revert ha hb hc; revert ℓ a b c; decide

variable (T d : ℕ) (f ψ : ℕ → Fin 3) (ℓ : Fin 3)

/-- Number of positions in `[0, T]` of colour `ℓ`. -/
abbrev nA : ℕ := ((range (T + 1)).filter (fun x => f x = ℓ)).card

/-- Repeated colours other than `ℓ` at distance `δ`: at most `d + 2 n`. -/
lemma S_bound (hP : ∀ i j, i < j → j ≤ T → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hd : ∀ k, k ≠ ℓ → ∃ u, 1 ≤ u ∧ u ≤ d ∧ ψ u = k)
    (δ : ℕ) (hδ : 1 ≤ δ) (hδT : δ ≤ T) (hψ : ψ δ ≠ ℓ) :
    ((range (T - δ + 1)).filter (fun x => f x = f (x + δ) ∧ f x ≠ ℓ)).card ≤ d + 2 * nA T f ℓ := by
  set N := T - δ + 1 with hN
  obtain ⟨γ', h1, h2, h3⟩ := third_colour ℓ (ψ δ) hψ
  obtain ⟨u, hu1, hud, hu⟩ := hd γ' h1
  set X1 := (range N).filter (fun x => f x = γ') with hX1
  set X2 := (range N).filter (fun x => f (x + δ) = γ') with hX2
  have s1 : 2 * X1.card ≤ N + u := by
    apply sparse
    intro x hx ⟨ha, hb⟩
    apply hP x (x + u) (by omega) (by omega)
    refine ⟨ha.trans hb.symm, ?_⟩
    rw [Nat.add_sub_cancel_left, hu, hb]
  have s2 : 2 * X2.card ≤ N + u := by
    apply sparse (fun x => f (x + δ) = γ')
    intro x hx ⟨ha, hb⟩
    apply hP (x + δ) (x + u + δ) (by omega) (by omega)
    refine ⟨ha.trans hb.symm, ?_⟩
    rw [show x + u + δ - (x + δ) = u by omega, hu, hb]
  set Z := (range N).filter (fun x => ¬ (f x = γ' ∨ f (x + δ) = γ')) with hZ
  have hUZ : (X1 ∪ X2).card + Z.card = N := by
    rw [hX1, hX2, ← Finset.filter_or, hZ, Finset.card_filter_add_card_filter_not, Finset.card_range]
  have hZle : Z.card ≤ 2 * nA T f ℓ := by
    have hsub : Z ⊆ (range N).filter (fun x => f (x + 0) = ℓ) ∪ (range N).filter (fun x => f (x + δ) = ℓ) := by
      intro x hx
      simp only [hZ, Finset.mem_filter, Finset.mem_range, not_or] at hx
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, add_zero]
      by_contra hcon
      push Not at hcon
      have ha : f x = ψ δ := by
        rcases h3 (f x) with h | h | h
        · exact absurd h (hcon.1 hx.1)
        · exact h
        · exact absurd h hx.2.1
      have hb : f (x + δ) = ψ δ := by
        rcases h3 (f (x + δ)) with h | h | h
        · exact absurd h (hcon.2 hx.1)
        · exact h
        · exact absurd h hx.2.2
      apply hP x (x + δ) (by omega) (by omega)
      refine ⟨ha.trans hb.symm, ?_⟩
      rw [Nat.add_sub_cancel_left, hb]
    have e1 := card_shift_le (fun y => f y = ℓ) N 0 (T + 1) (by omega)
    have e2 := card_shift_le (fun y => f y = ℓ) N δ (T + 1) (by omega)
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    simp only [nA] at e1 e2 ⊢
    omega
  have hSsub : (range N).filter (fun x => f x = f (x + δ) ∧ f x ≠ ℓ) ⊆ X1 ∩ X2 := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    simp only [hX1, hX2, Finset.mem_inter, Finset.mem_filter, Finset.mem_range]
    have hne : f x ≠ ψ δ := by
      intro hcon
      apply hP x (x + δ) (by omega) (by omega)
      refine ⟨hx.2.1, ?_⟩
      rw [Nat.add_sub_cancel_left, ← hx.2.1, hcon]
    have hx' : f x = γ' := by
      rcases h3 (f x) with h | h | h
      · exact absurd h hx.2.2
      · exact absurd h hne
      · exact h
    exact ⟨⟨hx.1, hx'⟩, hx.1, hx.2.1 ▸ hx'⟩
  have hIU := Finset.card_union_add_card_inter X1 X2
  have := Finset.card_le_card hSsub
  omega

theorem three_points (hP : ∀ i j, i < j → j ≤ T → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hd : ∀ k, k ≠ ℓ → ∃ u, 1 ≤ u ∧ u ≤ d ∧ ψ u = k)
    (p q r : ℕ) (hpq : p < q) (hqr : q < r) (hrT : r ≤ T)
    (hp : f p = ℓ) (hq : f q = ℓ) (hr : f r = ℓ) :
    T + 1 ≤ 3 * d + 9 * nA T f ℓ + (r - p) := by
  have hψ : ∀ i j, i < j → j ≤ T → f i = ℓ → f j = ℓ → ψ (j - i) ≠ ℓ := by
    intro i j hij hj hi hj' hcon
    exact hP i j hij hj ⟨hi.trans hj'.symm, hj'.trans hcon.symm⟩
  set δ1 := q - p
  set δ2 := r - q
  set δ3 := r - p
  have hcov : range (T - δ3 + 1) ⊆
      (range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ3) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = f (x + δ1 + δ2) ∧ f (x + δ1) ≠ ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f x = f (x + δ3) ∧ f x ≠ ℓ) := by
    intro x hx
    have h12 : x + δ1 + δ2 = x + δ3 := by omega
    simp only [Finset.mem_union, Finset.mem_filter, add_zero]
    by_cases a1 : f x = ℓ
    · left; left; left; left; left; exact ⟨hx, a1⟩
    by_cases a2 : f (x + δ1) = ℓ
    · left; left; left; left; right; exact ⟨hx, a2⟩
    by_cases a3 : f (x + δ3) = ℓ
    · left; left; left; right; exact ⟨hx, a3⟩
    rcases pigeon3 ℓ _ _ _ a1 a2 a3 with h | h | h
    · left; left; right; exact ⟨hx, h, a1⟩
    · left; right; exact ⟨hx, by rw [h12]; exact h, a2⟩
    · right; exact ⟨hx, h, a1⟩
  have hE1 := card_shift_le (fun y => f y = ℓ) (T - δ3 + 1) 0 (T + 1) (by omega)
  have hE2 := card_shift_le (fun y => f y = ℓ) (T - δ3 + 1) δ1 (T + 1) (by omega)
  have hE3 := card_shift_le (fun y => f y = ℓ) (T - δ3 + 1) δ3 (T + 1) (by omega)
  have hS1 := S_bound T d f ψ ℓ hP hd δ1 (by omega) (by omega)
    (hψ p q hpq (by omega) hp hq)
  have hS2 := S_bound T d f ψ ℓ hP hd δ2 (by omega) (by omega)
    (hψ q r hqr hrT hq hr)
  have hS3 := S_bound T d f ψ ℓ hP hd δ3 (by omega) (by omega)
    (hψ p r (by omega) hrT hp hr)
  have hF1 : ((range (T - δ3 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ)).card ≤
      ((range (T - δ1 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ)).card := by
    apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢
    exact ⟨by omega, hx.2⟩
  have hF2 : ((range (T - δ3 + 1)).filter
        (fun x => f (x + δ1) = f (x + δ1 + δ2) ∧ f (x + δ1) ≠ ℓ)).card ≤
      ((range (T - δ2 + 1)).filter (fun x => f x = f (x + δ2) ∧ f x ≠ ℓ)).card := by
    apply Finset.card_le_card_of_injOn (· + δ1)
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
      exact ⟨by omega, hx.2⟩
    · intro x _ y _ hxy
      simpa using hxy
  have hc := Finset.card_le_card hcov
  have u1 := Finset.card_union_le
    ((range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ3) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = f (x + δ1 + δ2) ∧ f (x + δ1) ≠ ℓ))
    ((range (T - δ3 + 1)).filter (fun x => f x = f (x + δ3) ∧ f x ≠ ℓ))
  have u2 := Finset.card_union_le
    ((range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ3) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ))
    ((range (T - δ3 + 1)).filter (fun x => f (x + δ1) = f (x + δ1 + δ2) ∧ f (x + δ1) ≠ ℓ))
  have u3 := Finset.card_union_le
    ((range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ3) = ℓ))
    ((range (T - δ3 + 1)).filter (fun x => f x = f (x + δ1) ∧ f x ≠ ℓ))
  have u4 := Finset.card_union_le
    ((range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ) ∪
      (range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ))
    ((range (T - δ3 + 1)).filter (fun x => f (x + δ3) = ℓ))
  have u5 := Finset.card_union_le
    ((range (T - δ3 + 1)).filter (fun x => f (x + 0) = ℓ))
    ((range (T - δ3 + 1)).filter (fun x => f (x + δ1) = ℓ))
  rw [Finset.card_range] at hc
  simp only [nA] at hS1 hS2 hS3 hE1 hE2 hE3 ⊢
  omega

end Rado.Three
