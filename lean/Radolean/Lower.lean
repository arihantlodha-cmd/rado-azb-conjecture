import Mathlib

/-!
# Lower bound for the 3-colour Rado number of `a x + b y = b z`

Ahmed, Zaman and Bright (arXiv 2505.12085, Conjecture 1.1) conjecture that for coprime
`a > b ≥ 3` with `a² + a + b > b² + a b` the 3-colour Rado number of `a x + b y = b z` is
`N = a³ + a² + (2b + 1) a + 1`; their Theorem 1.3 proves `R₃ ≥ N`.

This file formalises that lower bound for every such pair, and also for `b = 2`
(where their Observation 2.1 reports the same formula from computations for odd `7 ≤ a ≤ 30`):
the explicit colouring `col` of `[1, N - 1]` has no monochromatic solution.
-/

namespace Rado

/-- The conjectured value `a³ + a² + (2b+1) a + 1`. -/
def N3 (a b : ℕ) : ℕ := a ^ 3 + a ^ 2 + (2 * b + 1) * a + 1

/-- Start of the top colour-0 block, `N3 a b - a b`. -/
def top (a b : ℕ) : ℕ := a ^ 3 + a ^ 2 + a * b + a + 1

/-- The colouring: colour 0 on the top block, on non-multiples of `b` below `a b` and on
multiples of `b²` up to `a b²`; colour 1 on the other multiples of `b` up to `b (a² + a)`;
colour 2 on everything else. -/
def col (a b t : ℕ) : ℕ :=
  if top a b ≤ t then 0
  else if ¬ b ∣ t then (if t < a * b then 0 else 2)
  else if b ^ 2 ∣ t ∧ t ≤ a * b ^ 2 then 0
  else if t ≤ b * (a ^ 2 + a) then 1
  else 2

/-- A colouring `c` of `[1, n]` is good if no solution of `a x + b y = b z` in `[1, n]` is
monochromatic (solutions may repeat values). -/
def Good (a b n : ℕ) (c : ℕ → ℕ) : Prop :=
  ∀ x y z, 1 ≤ x → 1 ≤ y → 1 ≤ z → x ≤ n → y ≤ n → z ≤ n →
    a * x + b * y = b * z → ¬ (c x = c y ∧ c y = c z)

lemma col_lt (a b t : ℕ) : col a b t < 3 := by
  unfold col; split_ifs <;> omega

lemma col0 {a b t : ℕ} (h : col a b t = 0) :
    top a b ≤ t ∨ (¬ b ∣ t ∧ t < a * b) ∨ (t < top a b ∧ b ^ 2 ∣ t ∧ t ≤ a * b ^ 2) := by
  unfold col at h; split_ifs at h with h1 h2 h3 h4 <;> first | omega | tauto

lemma col1 {a b t : ℕ} (h : col a b t = 1) :
    t < top a b ∧ b ∣ t ∧ ¬ (b ^ 2 ∣ t ∧ t ≤ a * b ^ 2) ∧ t ≤ b * (a ^ 2 + a) := by
  unfold col at h; split_ifs at h with h1 h2 h3 h4 <;> first | omega | exact ⟨by omega, by tauto, h3, h4⟩

lemma col2 {a b t : ℕ} (h : col a b t = 2) :
    t < top a b ∧ ((¬ b ∣ t ∧ a * b ≤ t) ∨ (b ∣ t ∧ b * (a ^ 2 + a) < t)) := by
  unfold col at h; split_ifs at h with h1 h2 h3 h4 <;>
    first | omega | exact ⟨by omega, Or.inl ⟨h2, by omega⟩⟩ | exact ⟨by omega, Or.inr ⟨by tauto, by omega⟩⟩

set_option maxHeartbeats 1000000 in
theorem col_good (a b : ℕ) (hb : 2 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b)
    (hreg : b ^ 2 + a * b < a ^ 2 + a + b) :
    Good a b (N3 a b - 1) (col a b) := by
  intro x y z hx hy hz _ _ hzN heq ⟨h1, h2⟩
  have hb0 : 0 < b := by omega
  -- every solution has x = b u and z = y + a u
  have hbax : b ∣ a * x := by
    have : b ∣ a * x + b * y := by rw [heq]; exact Dvd.intro z rfl
    exact (Nat.dvd_add_left (Dvd.intro y rfl)).mp this
  have hbx : b ∣ x := hcop.symm.dvd_of_dvd_mul_left hbax
  obtain ⟨u, rfl⟩ := hbx
  have hu : 1 ≤ u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · subst h; simp at hx
    · exact h
  have hz' : z = y + a * u := by
    have : b * z = b * (y + a * u) := by rw [← heq]; ring
    exact Nat.eq_of_mul_eq_mul_left hb0 this
  subst hz'
  have hN : N3 a b = top a b + a * b := by unfold N3 top; ring
  have htop : top a b = a ^ 3 + a ^ 2 + a * b + a + 1 := rfl
  have hzlt : y + a * u < top a b + a * b := by omega
  -- the colour of x = b u
  have hc := col_lt a b (b * u)
  interval_cases hcx : col a b (b * u)
  · -- colour 0
    have hy0 := col0 h1.symm
    have hz0 := col0 (h2 ▸ h1).symm
    rcases col0 hcx with hx0 | hx0 | ⟨_, hx0, hx1⟩
    · -- b u in the top block: then u > a b and a u ≥ b u + u ≥ top + a b
      have hsq : b * b < a * a := Nat.mul_self_lt_mul_self hab
      have h3 : b * (a * b) < b * u := by
        have : a * (b * b) < a * (a * a) := Nat.mul_lt_mul_of_pos_left hsq (by omega)
        have : b * (a * b) < top a b := by rw [htop]; nlinarith
        omega
      have hu' : a * b < u := Nat.lt_of_mul_lt_mul_left h3
      have h4 : (b + 1) * u ≤ a * u := Nat.mul_le_mul_right u hab
      have h5 : (b + 1) * u = b * u + u := by ring
      omega
    · exact hx0.1 (Dvd.intro u rfl)
    · -- b u = b² k with k ≤ a
      have hbu : b ∣ u := by
        rw [pow_two] at hx0
        exact Nat.dvd_of_mul_dvd_mul_left hb0 hx0
      obtain ⟨k, rfl⟩ := hbu
      have hk : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with h | h
        · subst h; simp at hu
        · exact h
      have hka : k ≤ a := by
        have : b * b * k ≤ b * b * a := by nlinarith
        exact Nat.le_of_mul_le_mul_left this (by positivity)
      have hab_le : a * b * k ≥ a * b := by nlinarith
      rcases hy0 with hy1 | ⟨hy1, hy2⟩ | ⟨hy1, hy2, hy3⟩
      · nlinarith
      · -- y a small non-multiple of b: z is a non-multiple of b, so z must be in the top block
        have hzb : ¬ b ∣ y + a * (b * k) := by
          intro h; exact hy1 ((Nat.dvd_add_left (Dvd.intro (a * k) (by ring))).mp h)
        rcases hz0 with hz1 | ⟨_, hz2⟩ | ⟨_, hz2, _⟩
        · rw [htop] at hz1
          have : a * (b * k) ≤ a * (b * a) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b hka)
          nlinarith
        · nlinarith
        · exact hzb (dvd_trans (Dvd.intro b (by ring)) hz2)
      · -- y a multiple of b² up to a b²
        rcases hz0 with hz1 | ⟨hz1, _⟩ | ⟨_, hz2, hz3⟩
        · -- here the region condition a² + a + b > b² + a b is used
          rw [htop] at hz1
          have : a * (b * k) ≤ a * (b * a) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b hka)
          nlinarith [Nat.mul_le_mul_left a hreg]
        · exact hz1 (dvd_add (dvd_trans (Dvd.intro b (by ring)) hy2) (Dvd.intro (a * k) (by ring)))
        · -- b² ∣ a b k forces b ∣ k, then z > a b²
          have hdk : b ^ 2 ∣ a * (b * k) := (Nat.dvd_add_right hy2).mp hz2
          have hbk : b ∣ k := by
            have h' : b * b ∣ b * (a * k) := by rw [pow_two] at hdk; convert hdk using 1; ring
            have := Nat.dvd_of_mul_dvd_mul_left hb0 h'
            exact hcop.symm.dvd_of_dvd_mul_left this
          obtain ⟨k', rfl⟩ := hbk
          have hk' : 1 ≤ k' := by
            rcases Nat.eq_zero_or_pos k' with h | h
            · subst h; simp at hk
            · exact h
          have hyb : b ^ 2 ≤ y := Nat.le_of_dvd (by omega) hy2
          have h6 : b ^ 2 ≤ b * (b * k') := by
            rw [pow_two]; exact Nat.mul_le_mul_left b (Nat.le_mul_of_pos_right b hk')
          have h7 : a * b ^ 2 ≤ a * (b * (b * k')) := Nat.mul_le_mul_left a h6
          have h8 : 0 < b ^ 2 := by positivity
          omega
  · -- colour 1: x, y, z are multiples of b and a u = b(...) forces b ∣ u, u > a b
    obtain ⟨_, _, hx2, hx3⟩ := col1 hcx
    obtain ⟨_, hy1, _, _⟩ := col1 h1.symm
    obtain ⟨_, hz1, _, hz3⟩ := col1 (h2 ▸ h1).symm
    have hbau : b ∣ a * u := (Nat.dvd_add_right hy1).mp hz1
    have hbu : b ∣ u := hcop.symm.dvd_of_dvd_mul_left hbau
    obtain ⟨w, rfl⟩ := hbu
    have hw : a + 1 ≤ w := by
      by_contra hw
      apply hx2
      refine ⟨Dvd.intro w (by ring), ?_⟩
      have : w ≤ a := by omega
      nlinarith
    have hyb : b ≤ y := Nat.le_of_dvd (by omega) hy1
    have : a * (b * (a + 1)) ≤ a * (b * w) := Nat.mul_le_mul_left a (Nat.mul_le_mul_left b hw)
    nlinarith
  · -- colour 2: u ≥ a² + a + 1 and y > a b, so z reaches the top block
    obtain ⟨_, hx1⟩ := col2 hcx
    obtain ⟨_, hy1⟩ := col2 h1.symm
    obtain ⟨hz0, _⟩ := col2 (h2 ▸ h1).symm
    have hu2 : a ^ 2 + a + 1 ≤ u := by
      rcases hx1 with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd (Dvd.intro u rfl) h
      · exact (Nat.lt_of_mul_lt_mul_left h)
    have hy2 : a * b + 1 ≤ y := by
      rcases hy1 with ⟨h, h'⟩ | ⟨_, h'⟩
      · rcases Nat.lt_or_ge (a * b) y with h'' | h''
        · omega
        · exact absurd (by rw [le_antisymm h'' h']; exact Dvd.intro_left a rfl) h
      · nlinarith
    have : a * (a ^ 2 + a + 1) ≤ a * u := Nat.mul_le_mul_left a hu2
    rw [htop] at hz0
    nlinarith

/-- `R₃(a x + b y = b z) ≥ a³ + a² + (2b+1) a + 1` for coprime `a > b ≥ 2` with
`a² + a + b > b² + a b`: there is a good 3-colouring of `[1, N - 1]`. -/
theorem rado3_lower (a b : ℕ) (hb : 2 ≤ b) (hab : b < a) (hcop : Nat.Coprime a b)
    (hreg : b ^ 2 + a * b < a ^ 2 + a + b) :
    ∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good a b (N3 a b - 1) c :=
  ⟨col a b, col_lt a b, col_good a b hb hab hcop hreg⟩

/-- The case `b = 2` (odd `a ≥ 3`), which is not covered by Theorem 1.3 of Ahmed–Zaman–Bright. -/
theorem rado3_lower_b2 (a : ℕ) (ha : 3 ≤ a) (hodd : Odd a) :
    ∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good a 2 (N3 a 2 - 1) c := by
  refine rado3_lower a 2 le_rfl (by omega) ?_ (by nlinarith)
  exact Nat.Coprime.symm ((Nat.coprime_two_left).mpr hodd)

end Rado
