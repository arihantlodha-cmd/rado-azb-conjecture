import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_16_3 : (rcnf 16 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_16_3.lrat") (by native_decide)

/-- `R₃(16x + 3y = 3z) = 4465`. -/
theorem rado3_16_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 16 3 4465 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 16 3 (4465 - 1) c) := by
  have hN : N3 16 3 = 4465 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 16 3 (by norm_num) (by norm_num) rcnf_unsat_16_3,
    rado3_lower 16 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
