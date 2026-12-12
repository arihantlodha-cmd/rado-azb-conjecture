import Radolean.SmallD

/-!
# The stretch lemma (Lemma 12 of the paper), for `D ≤ 2a + 4`

`f : ℕ → Fin 3` on positions, `ψ : ℕ → Fin 3` on distances, with
* (P): no `i < j ≤ M` with `f i = f j = ψ (j - i)`;
* (G): `ψ` has no monochromatic solution of `a x + b y = b z` with `x, y ≥ 1`, `z ≤ M`.

`stretch`: if `f` takes only the values `x ≠ y` on a window `[t, t + h]`, and `ψ dx = x`, `ψ dy = y`, then `h` is small.
`gap`: the form used in Theorem 18 (`hgap` in `SmallD.lean`).
`no_small_D_full`: Theorem 18 from (P), (G) and the window lemma.
-/

namespace Rado.Stretch

/-! ### Periodic two-colourings of `ℕ` -/

section Per

variable (g : ℕ → Bool)

lemma shift_mul {δ : ℕ} (hδ : ∀ j, g (j + δ) = g j) (k j : ℕ) : g (j + k * δ) = g j := by
  induction k with
  | zero => simp
  | succ k ih => rw [add_one_mul, ← add_assoc, hδ, ih]

/-- A `P`-periodic `g` such that the shift by `dx` exchanges the two values. The exchanging shifts are
exactly `δ ≡ r (mod 2 r)` for some `r ≥ 1`. -/
theorem per_structure (P dx : ℕ) (hP0 : 0 < P) (hper : ∀ j, g (j + P) = g j)
    (hdx : ∀ j, g (j + dx) = !g j) :
    ∃ Q r, Q = 2 * r ∧ 1 ≤ r ∧ ∀ δ, (∀ j, g (j + δ) = !g j) ↔ δ % Q = r := by
  classical
  have hex : ∃ Q, 0 < Q ∧ ∀ j, g (j + Q) = g j := ⟨P, hP0, hper⟩
  set Q := Nat.find hex with hQdef
  have hQ : 0 < Q ∧ ∀ j, g (j + Q) = g j := Nat.find_spec hex
  have hmin : ∀ q, q < Q → ¬ (0 < q ∧ ∀ j, g (j + q) = g j) := fun q hq => Nat.find_min hex hq
  have Smod : ∀ δ, (∀ j, g (j + δ) = g j) → δ % Q = 0 := by
    intro δ hδ
    by_contra hne
    apply hmin (δ % Q) (Nat.mod_lt _ hQ.1) ⟨Nat.pos_of_ne_zero hne, ?_⟩
    intro j
    have h1 := shift_mul g hQ.2 (δ / Q) (j + δ % Q)
    rw [← h1, add_assoc, Nat.mod_add_div' δ Q]
    exact hδ j
  have Sdiv : ∀ δ, δ % Q = 0 → ∀ j, g (j + δ) = g j := by
    intro δ h j
    have := shift_mul g hQ.2 (δ / Q) j
    rwa [Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)] at this
  have Eiff : ∀ δ, (∀ j, g (j + δ) = !g j) ↔ δ % Q = dx % Q := by
    intro δ
    constructor
    · intro hE
      rcases le_total dx δ with hle | hle
      · have hS : ∀ j, g (j + (δ - dx)) = g j := by
          intro j
          have := hdx (j + (δ - dx))
          rw [add_assoc, Nat.sub_add_cancel hle, hE j] at this
          exact (Bool.not_inj this).symm
        exact ((Nat.modEq_iff_dvd' hle).2 (Nat.dvd_of_mod_eq_zero (Smod _ hS))).symm
      · have hS : ∀ j, g (j + (dx - δ)) = g j := by
          intro j
          have := hE (j + (dx - δ))
          rw [add_assoc, Nat.sub_add_cancel hle, hdx j] at this
          exact (Bool.not_inj this).symm
        exact (Nat.modEq_iff_dvd' hle).2 (Nat.dvd_of_mod_eq_zero (Smod _ hS))
    · intro hmod j
      rcases le_total dx δ with hle | hle
      · have hS := Sdiv _ (Nat.sub_mod_eq_zero_of_mod_eq hmod)
        calc g (j + δ) = g (j + dx + (δ - dx)) := by congr 1; omega
          _ = g (j + dx) := hS _
          _ = !g j := hdx j
      · have h1 := Sdiv _ (Nat.sub_mod_eq_zero_of_mod_eq hmod.symm) (j + δ)
        rw [show j + δ + (dx - δ) = j + dx by omega, hdx] at h1
        exact h1.symm
  have hr0 : dx % Q ≠ 0 := by
    intro h
    have h1 := Sdiv dx h 0
    rw [hdx 0] at h1
    cases h2 : g 0 <;> simp [h2] at h1
  have h2dx : (dx + dx) % Q = 0 := Smod _ (fun j => by rw [← add_assoc, hdx, hdx, Bool.not_not])
  have hrQ : dx % Q < Q := Nat.mod_lt _ hQ.1
  have hsum : (dx % Q + dx % Q) % Q = 0 := by rw [← Nat.add_mod]; exact h2dx
  have hQr : Q = dx % Q + dx % Q := by
    by_cases hlt : dx % Q + dx % Q < Q
    · rw [Nat.mod_eq_of_lt hlt] at hsum; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hsum; omega
  exact ⟨Q, dx % Q, by omega, Nat.pos_of_ne_zero hr0, Eiff⟩

/-- A non-exchanging shift is realised by both values, already within one period. -/
lemma both_pairs (P dx δ : ℕ) (hP0 : 0 < P) (hper : ∀ j, g (j + P) = g j)
    (hdx : ∀ j, g (j + dx) = !g j) (hδ : ¬ ∀ j, g (j + δ) = !g j) :
    (∃ j, j < P ∧ g j = true ∧ g (j + δ) = true) ∧ (∃ j, j < P ∧ g j = false ∧ g (j + δ) = false) := by
  push Not at hδ
  obtain ⟨j, hj⟩ := hδ
  have heq : g (j + δ) = g j := by cases h1 : g (j + δ) <;> cases h2 : g j <;> simp_all
  have red : ∀ i, g (i % P) = g i ∧ g (i % P + δ) = g (i + δ) := by
    intro i
    have e1 := shift_mul g hper (i / P) (i % P)
    have e2 := shift_mul g hper (i / P) (i % P + δ)
    rw [Nat.mod_add_div' i P] at e1
    rw [show i % P + δ + i / P * P = i + δ by have := Nat.mod_add_div' i P; omega] at e2
    exact ⟨e1.symm, e2.symm⟩
  have sh : g (j + dx) = !g j ∧ g (j + dx + δ) = !g j := by
    refine ⟨hdx j, ?_⟩
    rw [show j + dx + δ = j + δ + dx by omega, hdx, heq]
  have hlt := fun i => Nat.mod_lt i hP0
  cases hg : g j
  · refine ⟨⟨(j + dx) % P, hlt _, ?_, ?_⟩, ⟨j % P, hlt _, ?_, ?_⟩⟩
    · rw [(red _).1, sh.1, hg]; rfl
    · rw [(red _).2, sh.2, hg]; rfl
    · rw [(red _).1, hg]
    · rw [(red _).2, heq, hg]
  · refine ⟨⟨j % P, hlt _, ?_, ?_⟩, ⟨(j + dx) % P, hlt _, ?_, ?_⟩⟩
    · rw [(red _).1, hg]
    · rw [(red _).2, heq, hg]
    · rw [(red _).1, sh.1, hg]; rfl
    · rw [(red _).2, sh.2, hg]; rfl

end Per

/-- Among `1, 2, 3`, some `δ` avoids two residues `r` and `r - c` modulo `2 r ≥ 4`. -/
lemma avoid (Q r c : ℕ) (hQ : Q = 2 * r) (hr : 2 ≤ r) :
    ∃ δ, 1 ≤ δ ∧ δ ≤ 3 ∧ δ % Q ≠ r ∧ (δ + c) % Q ≠ r := by
  have key : ∀ d1 d2, d1 < d2 → d2 ≤ d1 + 2 → (d1 + c) % Q = r → (d2 + c) % Q = r → False := by
    intro d1 d2 h12 h22 e1 e2
    have hm : (d1 + c) % Q = (d2 + c) % Q := e1.trans e2.symm
    have hd := (Nat.modEq_iff_dvd' (show d1 + c ≤ d2 + c by omega)).1 hm
    have := Nat.le_of_dvd (by omega) hd
    omega
  have m1 : 1 % Q = 1 := Nat.mod_eq_of_lt (by omega)
  have m2 : 2 % Q = 2 := Nat.mod_eq_of_lt (by omega)
  have m3 : 3 % Q = 3 := Nat.mod_eq_of_lt (by omega)
  by_contra hne
  push Not at hne
  rcases (by omega : r = 2 ∨ 3 ≤ r) with h | h
  · exact key 1 3 (by omega) (by omega) (hne 1 (by omega) (by omega) (by omega))
      (hne 3 (by omega) (by omega) (by omega))
  · exact key 1 2 (by omega) (by omega) (hne 1 (by omega) (by omega) (by omega))
      (hne 2 (by omega) (by omega) (by omega))

lemma fin3_third (x y u v : Fin 3) (hxy : x ≠ y) (hu : u ≠ x ∧ u ≠ y) (hv : v ≠ x ∧ v ≠ y) : u = v := by
  revert x y u v; decide

/-! ### The stretch lemma -/

theorem stretch (a b M : ℕ) (f ψ : ℕ → Fin 3)
    (hP : ∀ i j, i < j → j ≤ M → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hG : ∀ x y z, 1 ≤ x → 1 ≤ y → z ≤ M → a * x + b * y = b * z → ¬ (ψ x = ψ y ∧ ψ y = ψ z))
    (hb : 1 ≤ b) (hba : b ≤ a) (t h : ℕ) (hth : t + h ≤ M) (x y : Fin 3) (hxy : x ≠ y)
    (hwin : ∀ j, j ≤ h → f (t + j) = x ∨ f (t + j) = y)
    (dx dy : ℕ) (hdx1 : 1 ≤ dx) (hdy1 : 1 ≤ dy) (hψx : ψ dx = x) (hψy : ψ dy = y)
    (h1 : dx + dy + dx ≤ h + 1) (h2 : dx + dy + dy ≤ h + 1) (h3 : dx + dy + 2 * a + 3 ≤ h) : False := by
  set P := dx + dy with hPdef
  -- one step along `dx` or `dy` changes the colour
  have stepx : ∀ i, i + dx ≤ h → f (t + i) = x → f (t + (i + dx)) = y := by
    intro i hi hfx
    rcases hwin (i + dx) hi with h' | h'
    · exact absurd ⟨hfx.trans h'.symm, by rw [show t + (i + dx) - (t + i) = dx by omega, h', hψx]⟩
        (hP (t + i) (t + (i + dx)) (by omega) (by omega))
    · exact h'
  have stepy : ∀ i, i + dy ≤ h → f (t + i) = y → f (t + (i + dy)) = x := by
    intro i hi hfy
    rcases hwin (i + dy) hi with h' | h'
    · exact h'
    · exact absurd ⟨hfy.trans h'.symm, by rw [show t + (i + dy) - (t + i) = dy by omega, h', hψy]⟩
        (hP (t + i) (t + (i + dy)) (by omega) (by omega))
  -- periodicity on the window
  have hperiod : ∀ j, j + P ≤ h → f (t + (j + P)) = f (t + j) := by
    intro j hj
    rcases hwin j (by omega) with hx | hy
    · have e1 := stepx j (by omega) hx
      have e2 := stepy (j + dx) (by omega) e1
      rw [show j + dx + dy = j + P by omega] at e2
      rw [e2, hx]
    · have e1 := stepy j (by omega) hy
      have e2 := stepx (j + dy) (by omega) e1
      rw [show j + dy + dx = j + P by omega] at e2
      rw [e2, hy]
  have hagree : ∀ j, j ≤ h → f (t + j) = f (t + j % P) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_cases hjP : j < P
      · rw [Nat.mod_eq_of_lt hjP]
      · have e := hperiod (j - P) (by omega)
        rw [show j - P + P = j by omega] at e
        rw [e, ih (j - P) (by omega) (by omega), Nat.mod_eq_sub_mod (show P ≤ j by omega)]
  -- the periodic two-colouring
  set g : ℕ → Bool := fun j => decide (f (t + j % P) = x) with hg
  have hP0 : 0 < P := by omega
  have hper : ∀ j, g (j + P) = g j := by intro j; simp [hg, Nat.add_mod_right]
  have hdxg : ∀ j, g (j + dx) = !g j := by
    intro j
    have hr := Nat.mod_lt j hP0
    have hmod : (j + dx) % P = (j % P + dx) % P := (Nat.mod_add_mod j P dx).symm
    simp only [hg, hmod]
    rcases hwin (j % P) (by omega) with hx | hy
    · have e := stepx (j % P) (by omega) hx
      rw [hagree _ (by omega)] at e
      have e' : f (t + (j + dx) % P) = y := by rw [hmod]; exact e
      simp [hx, e', hxy.symm]
    · have hne : f (t + j % P) ≠ x := by rw [hy]; exact hxy.symm
      suffices f (t + (j % P + dx) % P) = x by
        have e' : f (t + (j + dx) % P) = x := by rw [hmod]; exact this
        simp [e', hne]
      by_contra hc
      have hy' : f (t + (j % P + dx) % P) = y := (hwin _ (by have := Nat.mod_lt (j % P + dx) hP0; omega)).resolve_left hc
      have e := stepy _ (by have := Nat.mod_lt (j % P + dx) hP0; omega) hy'
      rw [hagree _ (by have := Nat.mod_lt (j % P + dx) hP0; omega)] at e
      have : ((j % P + dx) % P + dy) % P = j % P := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, ← hPdef, Nat.add_mod_right, Nat.mod_mod]
      rw [this, hy] at e
      exact hxy e.symm
  obtain ⟨Q, r, hQ, hr1, hE⟩ := per_structure g P dx hP0 hper hdxg
  -- distances that do not exchange the colours have the third colour
  have hz : ∀ δ, 1 ≤ δ → δ + P ≤ h + 1 → δ % Q ≠ r → ψ δ ≠ x ∧ ψ δ ≠ y := by
    intro δ hδ1 hδh hδr
    have hne : ¬ ∀ j, g (j + δ) = !g j := fun hall => hδr ((hE δ).1 hall)
    obtain ⟨⟨j0, hj0, gj0, gj0'⟩, ⟨j1, hj1, gj1, gj1'⟩⟩ := both_pairs g P dx δ hP0 hper hdxg hne
    simp only [hg, decide_eq_true_eq, decide_eq_false_iff_not] at gj0 gj0' gj1 gj1'
    rw [Nat.mod_eq_of_lt hj0] at gj0
    rw [Nat.mod_eq_of_lt hj1] at gj1
    rw [← hagree _ (by omega)] at gj0' gj1'
    have fy1 : f (t + j1) = y := (hwin j1 (by omega)).resolve_left gj1
    have fy1' : f (t + (j1 + δ)) = y := (hwin _ (by omega)).resolve_left gj1'
    constructor
    · intro hψ
      exact hP (t + j0) (t + (j0 + δ)) (by omega) (by omega)
        ⟨gj0.trans gj0'.symm, by rw [show t + (j0 + δ) - (t + j0) = δ by omega, gj0', hψ]⟩
    · intro hψ
      exact hP (t + j1) (t + (j1 + δ)) (by omega) (by omega)
        ⟨fy1.trans fy1'.symm, by rw [show t + (j1 + δ) - (t + j1) = δ by omega, fy1', hψ]⟩
  -- (G) with the solutions `(c b, v, v + c a)`: `ψ (c b)` is not the third colour, so `c b` exchanges
  have hexch : ∀ c δ, 1 ≤ c → c ≤ 2 → 1 ≤ δ → δ ≤ 3 → δ % Q ≠ r → (δ + c * a) % Q ≠ r →
      (c * b) % Q = r := by
    intro c δ hc1 hc2 hδ1 hδ3 hδr hδr'
    have z1 := hz δ hδ1 (by nlinarith) hδr
    have z2 := hz (δ + c * a) (by omega) (by nlinarith) hδr'
    have heq := fin3_third x y _ _ hxy z1 z2
    by_contra hcb
    have z3 := hz (c * b) (by nlinarith) (by nlinarith) hcb
    have heq' := fin3_third x y _ _ hxy z3 z1
    exact hG (c * b) δ (δ + c * a) (by nlinarith) hδ1 (by nlinarith) (by ring) ⟨heq', heq⟩
  -- `2 b` exchanges
  have h2b : (2 * b) % Q = r := by
    rcases (by omega : r = 1 ∨ 2 ≤ r) with hr | hr
    · subst hr
      exact hexch 2 2 (by omega) le_rfl (by omega) (by omega) (by rw [hQ]; omega) (by rw [hQ]; omega)
    · obtain ⟨δ, hδ1, hδ3, hδr, hδr'⟩ := avoid Q r (2 * a) hQ hr
      exact hexch 2 δ (by omega) le_rfl hδ1 hδ3 hδr hδr'
  rcases (by omega : r = 1 ∨ 2 ≤ r) with hr | hr
  · subst hr; rw [hQ] at h2b; omega
  · -- `b` exchanges too, so `2 b` does not
    obtain ⟨δ, hδ1, hδ3, hδr, hδr'⟩ := avoid Q r a hQ hr
    have hb' := hexch 1 δ le_rfl (by omega) hδ1 hδ3 hδr (by simpa using hδr')
    rw [one_mul] at hb'
    rw [two_mul, Nat.add_mod, hb', show r + r = Q by omega, Nat.mod_self] at h2b
    omega

/-- The other colour of `{0, 1}`. -/
def other (ℓ : Fin 3) : Fin 3 := if ℓ = 0 then 1 else 0

lemma other_cases (ℓ v : Fin 3) (hℓ : ℓ ≠ 2) (hv : v ≠ ℓ) : v = other ℓ ∨ v = 2 := by
  revert ℓ v; decide

lemma other_ne (ℓ : Fin 3) (hℓ : ℓ ≠ 2) : other ℓ ≠ 2 ∧ other ℓ ≠ ℓ := by revert ℓ; decide

lemma other_mem (ℓ : Fin 3) (hℓ : ℓ ≠ 2) : other ℓ = 0 ∨ other ℓ = 1 := by revert ℓ; decide

/-- The stretch lemma in the form used in Theorem 18. -/
theorem gap (a b M D : ℕ) (f ψ : ℕ → Fin 3)
    (hP : ∀ i j, i < j → j ≤ M → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hG : ∀ x y z, 1 ≤ x → 1 ≤ y → z ≤ M → a * x + b * y = b * z → ¬ (ψ x = ψ y ∧ ψ y = ψ z))
    (hb : 1 ≤ b) (hba : b ≤ a) (hDa : D ≤ 2 * a + 4) (hψD : ψ D = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 1) :
    ∀ ℓ : Fin 3, ℓ ≠ 2 → ∀ t h, t + h ≤ M →
      (∀ j, t ≤ j → j ≤ t + h → f j ≠ ℓ) → h < 2 * D + 2 * a + 2 := by
  intro ℓ hℓ t h hth hno
  by_contra hh
  push Not at hh
  obtain ⟨u, hu1, huD, hψu⟩ : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = other ℓ := by
    rcases other_mem ℓ hℓ with e | e
    · rw [e]; exact h0
    · rw [e]; exact h1
  exact stretch a b M f ψ hP hG hb hba t h hth (other ℓ) 2 (other_ne ℓ hℓ).1
    (fun j hj => other_cases ℓ _ hℓ (hno (t + j) (by omega) (by omega)))
    u D hu1 (by omega) hψu hψD (by omega) (by omega) (by omega)

/-- Theorem 18, from (P), (G) and the window lemma: no colouring with `3 ≤ D ≤ 46` when `a ≥ 33`. -/
theorem no_small_D_full (a b D T0 m : ℕ) (f ψ : ℕ → Fin 3)
    (ha : 33 ≤ a) (hb : 1 ≤ b) (hba : b ≤ a) (hD3 : 3 ≤ D) (hD : D ≤ 46) (hm : m ≤ 4) (h2m : 2 * m ≤ T0)
    (hT0 : T0 ≤ 142) (hI : D + 10 ≤ T0 + 1 - 2 * m) (hI37 : 37 ≤ T0 + 1 - 2 * m)
    (hWin : Rado.Small.WindowStatement D T0 m)
    (hP : ∀ i j, i < j → j ≤ a ^ 2 + a + 1 → ¬ (f i = f j ∧ f j = ψ (j - i)))
    (hG : ∀ x y z, 1 ≤ x → 1 ≤ y → z ≤ a ^ 2 + a + 1 → a * x + b * y = b * z → ¬ (ψ x = ψ y ∧ ψ y = ψ z))
    (hlt : ∀ u, 1 ≤ u → u < D → ψ u ≠ 2) (hψD : ψ D = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < D ∧ ψ u = 1) : False :=
  Rado.Small.no_small_D a D T0 m f ψ ha hD3 hD hm h2m hT0 hI hI37 hP hψD h0 h1
    (Rado.Small.hW_of_window D T0 m _ hWin f ψ hP hlt hψD h0 h1)
    (gap a b _ D f ψ hP hG hb hba (by omega) hψD h0 h1)

end Rado.Stretch
