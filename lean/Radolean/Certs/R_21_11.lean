import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_11 : (rcnf 21 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_11.lrat") (by native_decide)

/-- `R₃(21x + 11y = 11z) = 10186`. -/
theorem rado3_21_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 11 10186 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 11 (10186 - 1) c) := by
  have hN : N3 21 11 = 10186 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 11 (by norm_num) (by norm_num) rcnf_unsat_21_11,
    rado3_lower 21 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
