import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_23 : (rcnf 58 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_23.lrat") (by native_decide)

/-- `R₃(58x + 23y = 23z) = 201203`. -/
theorem rado3_58_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 23 201203 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 23 (201203 - 1) c) := by
  have hN : N3 58 23 = 201203 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 23 (by norm_num) (by norm_num) rcnf_unsat_58_23,
    rado3_lower 58 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
