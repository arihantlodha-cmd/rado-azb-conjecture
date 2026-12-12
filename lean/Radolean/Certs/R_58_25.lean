import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_25 : (rcnf 58 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_25.lrat") (by native_decide)

/-- `R₃(58x + 25y = 25z) = 201435`. -/
theorem rado3_58_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 25 201435 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 25 (201435 - 1) c) := by
  have hN : N3 58 25 = 201435 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 25 (by norm_num) (by norm_num) rcnf_unsat_58_25,
    rado3_lower 58 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
