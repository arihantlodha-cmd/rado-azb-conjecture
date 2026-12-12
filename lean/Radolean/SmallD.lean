import Radolean.Window
import Radolean.ThreePoints

/-!
# Small `D` (Theorem 18 of the paper), from the window lemma and the stretch lemma

`f : ℕ → Fin 3` on positions `0..M` with `M = a^2 + a + 1`, `ψ : ℕ → Fin 3` on distances, with property (P):
no `i < j ≤ M` with `f i = f j = ψ (j - i)`. The colours are named so that `ψ D = 2` and both `0` and `1`
occur among `ψ 1, ..., ψ (D - 1)`.

Inputs:
* `hW`: the conclusion of the window lemma (Lemma 17) for every window `[s, s + T0] ⊆ [0, M]`.
  `hW_of_window` derives it from the statement proved for each `D` in `Radolean/CertsWin/W_D.lean`.
* `hgap`: the conclusion of the stretch lemma (Lemma 12) for the colours `0, 1`.

`no_small_D` derives a contradiction for `a ≥ 33`, `3 ≤ D ≤ 46`.
-/

namespace Rado.Small

open Finset

/-- Number of `i < L` with `f (s + i) = c`, i.e. the colour-`c` count of `f` on `[s, s + L)`. -/
def cntI (f : ℕ → Fin 3) (s L : ℕ) (c : Fin 3) : ℕ := ((range L).filter (fun i => f (s + i) = c)).card

lemma cntI_zero (f : ℕ → Fin 3) (s : ℕ) (c : Fin 3) : cntI f s 0 c = 0 := by simp [cntI]

lemma cntI_succ (f : ℕ → Fin 3) (s L : ℕ) (c : Fin 3) :
    cntI f s (L + 1) c = cntI f s L c + if f (s + L) = c then 1 else 0 := by
  unfold cntI
  rw [range_add_one, filter_insert]
  by_cases h : f (s + L) = c
  · simp only [h, ↓reduceIte]
    rw [card_insert_of_notMem (by simp)]
  · simp only [h, ↓reduceIte, add_zero]

lemma cntI_add (f : ℕ → Fin 3) (s L₁ L₂ : ℕ) (c : Fin 3) :
    cntI f s (L₁ + L₂) c = cntI f s L₁ c + cntI f (s + L₁) L₂ c := by
  induction L₂ with
  | zero => simp [cntI_zero]
  | succ L ih =>
    rw [← add_assoc, cntI_succ, ih, cntI_succ, add_assoc s L₁ L]
    omega

lemma cntI_mono (f : ℕ → Fin 3) (s : ℕ) {L L' : ℕ} (h : L ≤ L') (c : Fin 3) :
    cntI f s L c ≤ cntI f s L' c := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cntI_add]; omega

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by revert x; decide

lemma fin3_pair (c c' : Fin 3) (hc : c ≠ 2) (hc' : c' ≠ 2) (h : c ≠ c') :
    (c = 0 ∧ c' = 1) ∨ (c = 1 ∧ c' = 0) := by
  revert c c'; decide

lemma cntI_le (f : ℕ → Fin 3) (s L : ℕ) (c : Fin 3) : cntI f s L c ≤ L := by
  induction L with
  | zero => simp [cntI_zero]
  | succ L ih => rw [cntI_succ]; split_ifs <;> omega

/-- Every position has one of the three colours. -/
lemma cntI_part (f : ℕ → Fin 3) (s L : ℕ) : L ≤ cntI f s L 0 + cntI f s L 1 + cntI f s L 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    simp only [cntI_succ]
    rcases fin3_cases (f (s + L)) with h | h | h <;> simp [h] <;> omega

/-- A colour class with no two elements at distance `D`. -/
lemma cntI_sparse (f : ℕ → Fin 3) (s L D : ℕ) (c : Fin 3)
    (h : ∀ x, x + D < L → ¬ (f (s + x) = c ∧ f (s + x + D) = c)) :
    2 * cntI f s L c ≤ L + D := by
  have := Rado.Three.sparse (fun x => f (s + x) = c) L D (fun x hx => by
    simpa [add_assoc] using h x hx)
  simpa [cntI] using this

section light

variable (f : ℕ → Fin 3) (M T0 m D : ℕ)

/-- Window `s` is `[s + m, s + T0 - m]`, of length `T0 + 1 - 2 m`. -/
abbrev win (s : ℕ) (c : Fin 3) : ℕ := cntI f (s + m) (T0 + 1 - 2 * m) c

lemma not_both (hsp : ∀ x, x + D ≤ M → ¬ (f x = 2 ∧ f (x + D) = 2))
    (hI : D + 10 ≤ T0 + 1 - 2 * m) (h2m : 2 * m ≤ T0) (s : ℕ) (hs : s + T0 ≤ M) :
    ¬ (win f T0 m s 0 ≤ 2 ∧ win f T0 m s 1 ≤ 2) := by
  rintro ⟨h0, h1⟩
  have hp := cntI_part f (s + m) (T0 + 1 - 2 * m)
  have hq := cntI_sparse f (s + m) (T0 + 1 - 2 * m) D 2 (fun x hx => hsp _ (by omega))
  simp only [win] at h0 h1
  omega

lemma no_switch (hsp : ∀ x, x + D ≤ M → ¬ (f x = 2 ∧ f (x + D) = 2))
    (hI : D + 10 ≤ T0 + 1 - 2 * m) (h2m : 2 * m ≤ T0) (s : ℕ) (hs : s + 1 + T0 ≤ M)
    (c c' : Fin 3) (hc : c ≠ 2) (hc' : c' ≠ 2) (hcc : c ≠ c') :
    ¬ (win f T0 m s c ≤ 2 ∧ win f T0 m (s + 1) c' ≤ 2) := by
  rintro ⟨h0, h1⟩
  simp only [win] at h0 h1
  set I := T0 + 1 - 2 * m with hIdef
  -- the common part `[s + m + 1, s + m + I)` of the two windows
  have e1 : cntI f (s + m) I c = cntI f (s + m) 1 c + cntI f (s + m + 1) (I - 1) c := by
    rw [← cntI_add]; congr 1; omega
  have e2 : cntI f (s + 1 + m) I c' = cntI f (s + 1 + m) (I - 1) c' + cntI f (s + 1 + m + (I - 1)) 1 c' := by
    rw [← cntI_add]; congr 1; omega
  have e3 : s + 1 + m = s + m + 1 := by omega
  rw [e3] at e2
  have hp := cntI_part f (s + m + 1) (I - 1)
  have hq := cntI_sparse f (s + m + 1) (I - 1) D 2 (fun x hx => hsp _ (by omega))
  rw [e3] at h1
  rcases fin3_pair c c' hc hc' hcc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- One colour `ℓ ∈ {0, 1}` is light (at most twice) in every window. -/
theorem one_light (hsp : ∀ x, x + D ≤ M → ¬ (f x = 2 ∧ f (x + D) = 2))
    (hI : D + 10 ≤ T0 + 1 - 2 * m) (h2m : 2 * m ≤ T0)
    (hW : ∀ s, s + T0 ≤ M → win f T0 m s 0 ≤ 2 ∨ win f T0 m s 1 ≤ 2) :
    ∃ ℓ : Fin 3, ℓ ≠ 2 ∧ ∀ s, s + T0 ≤ M → win f T0 m s ℓ ≤ 2 := by
  by_cases hM : T0 ≤ M
  · refine ⟨if win f T0 m 0 0 ≤ 2 then 0 else 1, by split_ifs <;> decide, ?_⟩
    intro s hs
    induction s with
    | zero =>
      split_ifs with h
      · exact h
      · rcases hW 0 (by omega) with h' | h'
        · exact absurd h' h
        · exact h'
    | succ s ih =>
      have ih' := ih (by omega)
      set ℓ : Fin 3 := if win f T0 m 0 0 ≤ 2 then 0 else 1 with hℓ
      have hℓ2 : ℓ ≠ 2 := by rw [hℓ]; split_ifs <;> decide
      rcases hW (s + 1) hs with h' | h'
      · by_cases e : ℓ = 0
        · rw [e]; exact h'
        · exact absurd ⟨ih', h'⟩ (no_switch f M T0 m D hsp hI h2m s (by omega) ℓ 0 hℓ2 (by decide) e)
      · by_cases e : ℓ = 1
        · rw [e]; exact h'
        · exact absurd ⟨ih', h'⟩ (no_switch f M T0 m D hsp hI h2m s (by omega) ℓ 1 hℓ2 (by decide) e)
  · exact ⟨0, by decide, fun s hs => by omega⟩

/-- Covering `[m, m + L)` by windows. -/
lemma cover (ℓ : Fin 3) (h2m : 2 * m ≤ T0) (hTM : T0 ≤ M)
    (hℓ : ∀ s, s + T0 ≤ M → win f T0 m s ℓ ≤ 2) :
    ∀ k L, L ≤ k * (T0 + 1 - 2 * m) → L + 2 * m ≤ M + 1 → cntI f m L ℓ ≤ 2 * k := by
  intro k
  induction k with
  | zero => intro L hL _; simp at hL; subst hL; simp [cntI_zero]
  | succ k ih =>
    intro L hL hLM
    by_cases hLI : L ≤ T0 + 1 - 2 * m
    · have h0 := hℓ 0 (by omega)
      simp only [win, zero_add] at h0
      have := cntI_mono f m hLI ℓ
      omega
    · have e : cntI f m L ℓ = cntI f m (L - (T0 + 1 - 2 * m)) ℓ +
          cntI f (m + (L - (T0 + 1 - 2 * m))) (T0 + 1 - 2 * m) ℓ := by
        rw [← cntI_add]; congr 1; omega
      have h1 := hℓ (L - (T0 + 1 - 2 * m)) (by omega)
      simp only [win] at h1
      rw [show L - (T0 + 1 - 2 * m) + m = m + (L - (T0 + 1 - 2 * m)) by omega] at h1
      rw [add_one_mul] at hL
      have h2 := ih (L - (T0 + 1 - 2 * m)) (by omega) (by omega)
      omega

end light

/-- The input from the window lemma, in the form proved for each `D` in `CertsWin/W_D.lean`. -/
def WindowStatement (D T m : ℕ) : Prop :=
  ∀ F P : ℕ → ℕ, (∀ j, F j < 3) → (∀ u, P u < 3) →
    (∀ i j, i < j → j ≤ T → ¬ (F i = F j ∧ F j = P (j - i))) →
    (∀ u, 1 ≤ u → u < D → P u ≠ 2) → P D = 2 →
    (∃ u, 1 ≤ u ∧ u < D ∧ P u = 0) → (∃ u, 1 ≤ u ∧ u < D ∧ P u = 1) →
    Rado.Win.cnt F m 0 (Rado.Win.nI T m) ≤ 2 ∨ Rado.Win.cnt F m 1 (Rado.Win.nI T m) ≤ 2

lemma cnt_eq_cntI (f : ℕ → Fin 3) (s m : ℕ) (c : Fin 3) (j : ℕ) :
    Rado.Win.cnt (fun x => (f (s + x)).val) m c.val j = cntI f (s + m) j c := by
  induction j with
  | zero => simp [Rado.Win.cnt_zero, cntI_zero]
  | succ j ih =>
    rw [Rado.Win.cnt_succ, cntI_succ, ih, add_assoc]
    congr 1
    simp [Fin.val_inj]

/-- The window lemma applied to the window starting at `s`. -/
theorem hW_of_window (D T0 m M : ℕ) (hW : WindowStatement D T0 m) (f ψ : ℕ → Fin 3)
    (hP : ∀ i j, i < j → j ≤ M → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < D → ψ u ≠ 2) (hD : ψ D = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 1) :
    ∀ s, s + T0 ≤ M → win f T0 m s 0 ≤ 2 ∨ win f T0 m s 1 ≤ 2 := by
  intro s hs
  have := hW (fun x => (f (s + x)).val) (fun u => (ψ u).val) (fun j => (f _).isLt) (fun u => (ψ u).isLt)
    (by
      intro i j hij hj ⟨e1, e2⟩
      exact hP (s + i) (s + j) (by omega) (by omega)
        ⟨Fin.ext e1, by rw [show s + j - (s + i) = j - i by omega]; exact Fin.ext e2⟩)
    (fun u h1u hu e => hlt u h1u hu (Fin.ext e))
    (by simp [hD])
    (by obtain ⟨u, a, b, c⟩ := h0; exact ⟨u, a, b, by simp [c]⟩)
    (by obtain ⟨u, a, b, c⟩ := h1; exact ⟨u, a, b, by simp [c]⟩)
  have e0 := cnt_eq_cntI f s m 0 (Rado.Win.nI T0 m)
  have e1 := cnt_eq_cntI f s m 1 (Rado.Win.nI T0 m)
  rw [Fin.val_zero] at e0
  rw [Fin.val_one] at e1
  rw [e0, e1] at this
  simpa [win, Rado.Win.nI] using this

/-- Three light points within `2 β + 2`, from the stretch lemma (gaps of the light colour). -/
lemma three_close (f : ℕ → Fin 3) (M β : ℕ) (ℓ : Fin 3) (hβ : 3 * β + 2 ≤ M)
    (hgap : ∀ t h, t + h ≤ M → (∀ j, t ≤ j → j ≤ t + h → f j ≠ ℓ) → h < β) :
    ∃ p q r, p < q ∧ q < r ∧ r ≤ M ∧ f p = ℓ ∧ f q = ℓ ∧ f r = ℓ ∧ r - p ≤ 2 * β + 2 := by
  have next : ∀ t, t + β ≤ M → ∃ x, t ≤ x ∧ x ≤ t + β ∧ f x = ℓ := by
    intro t ht
    by_contra hne
    push Not at hne
    have := hgap t β ht (fun j h1 h2 => hne j h1 h2)
    omega
  obtain ⟨p, -, hp, fp⟩ := next 0 (by omega)
  obtain ⟨q, hq1, hq2, fq⟩ := next (p + 1) (by omega)
  obtain ⟨r, hr1, hr2, fr⟩ := next (q + 1) (by omega)
  exact ⟨p, q, r, by omega, by omega, by omega, fp, fq, fr, by omega⟩

/-- Theorem 18: no colouring with `3 ≤ D ≤ 46` when `a ≥ 33`. -/
theorem no_small_D (a D T0 m : ℕ) (f ψ : ℕ → Fin 3)
    (ha : 33 ≤ a) (hD3 : 3 ≤ D) (hD : D ≤ 46) (hm : m ≤ 4) (h2m : 2 * m ≤ T0) (hT0 : T0 ≤ 142)
    (hI : D + 10 ≤ T0 + 1 - 2 * m) (hI37 : 37 ≤ T0 + 1 - 2 * m)
    (hP : ∀ i j, i < j → j ≤ a ^ 2 + a + 1 → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hψD : ψ D = 2) (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 1)
    (hW : ∀ s, s + T0 ≤ a ^ 2 + a + 1 → win f T0 m s 0 ≤ 2 ∨ win f T0 m s 1 ≤ 2)
    (hgap : ∀ ℓ : Fin 3, ℓ ≠ 2 → ∀ t h, t + h ≤ a ^ 2 + a + 1 →
      (∀ j, t ≤ j → j ≤ t + h → f j ≠ ℓ) → h < 2 * D + 2 * a + 2) : False := by
  set M := a ^ 2 + a + 1 with hMdef
  have ha2 : 33 * a ≤ a ^ 2 := by nlinarith
  obtain ⟨I, hIeq⟩ : ∃ I, I = T0 + 1 - 2 * m := ⟨_, rfl⟩
  have hsp : ∀ x, x + D ≤ M → ¬ (f x = 2 ∧ f (x + D) = 2) := by
    intro x hx ⟨e1, e2⟩
    exact hP x (x + D) (by omega) hx ⟨e1.trans e2.symm, by rw [show x + D - x = D by omega, e2, hψD]⟩
  obtain ⟨ℓ, hℓ2, hℓ⟩ := one_light f M T0 m D hsp hI h2m hW
  -- counting: `n ≤ 2 k + 2 m` with `k = ⌈(M + 1 - 2 m) / I⌉`
  obtain ⟨L, hLdef⟩ : ∃ L, L = M + 1 - 2 * m := ⟨_, rfl⟩
  obtain ⟨k, hkdef⟩ : ∃ k, k = (L + I - 1) / I := ⟨_, rfl⟩
  have hkI : I * k ≤ L + I - 1 := by rw [hkdef]; exact Nat.mul_div_le (L + I - 1) I
  have hLk : L ≤ k * I := by
    have := Nat.lt_mul_div_succ (L + I - 1) (show 0 < I by omega)
    rw [← hkdef, mul_add_one] at this
    rw [Nat.mul_comm]; omega
  have hc := cover f M T0 m ℓ h2m (by omega) hℓ k L (by rw [← hIeq]; exact hLk) (by omega)
  have e1 := cntI_add f 0 m L ℓ
  have e2 := cntI_add f 0 (m + L) m ℓ
  simp only [zero_add] at e1 e2
  rw [show m + L + m = M + 1 by omega] at e2
  have hn : cntI f 0 (M + 1) ℓ ≤ 2 * k + 2 * m := by
    have := cntI_le f 0 m ℓ; have := cntI_le f (m + L) m ℓ; omega
  -- three close light points
  obtain ⟨p, q, r, hpq, hqr, hrM, fp, fq, fr, hrp⟩ :=
    three_close f M (2 * D + 2 * a + 2) ℓ (by omega) (hgap ℓ hℓ2)
  -- the three-points lemma
  have hd : ∀ c, c ≠ ℓ → ∃ u, 1 ≤ u ∧ u ≤ D ∧ ψ u = c := by
    intro c _
    rcases fin3_cases c with rfl | rfl | rfl
    · obtain ⟨u, a1, a2, a3⟩ := h0; exact ⟨u, a1, by omega, a3⟩
    · obtain ⟨u, a1, a2, a3⟩ := h1; exact ⟨u, a1, by omega, a3⟩
    · exact ⟨D, by omega, le_rfl, hψD⟩
  have h3 := Rado.Three.three_points M D f ψ ℓ hP hd p q r hpq hqr hrM fp fq fr
  have hnA : Rado.Three.nA M f ℓ = cntI f 0 (M + 1) ℓ := by simp [Rado.Three.nA, cntI]
  rw [hnA] at h3
  -- arithmetic: with `M + 1 = Z + 4 a + 418`, `I Z ≤ 18 M`, so `37 Z ≤ 18 M`, false for `a ≥ 33`
  have A : M + 1 ≤ 4 * a + 400 + 18 * k := by omega
  obtain ⟨Z, hZ⟩ : ∃ Z, M + 1 = Z + (4 * a + 418) := ⟨M + 1 - (4 * a + 418), by omega⟩
  have A' : Z + 18 ≤ 18 * k := by omega
  have C := Nat.mul_le_mul_left I A'
  rw [Nat.mul_add, Nat.mul_left_comm] at C
  have B : I * k ≤ M + I := by omega
  have E : 37 * Z ≤ I * Z := Nat.mul_le_mul_right Z (by omega)
  omega

end Rado.Small
