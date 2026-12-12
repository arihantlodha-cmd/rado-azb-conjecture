import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_9 : (rcnf 58 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_9.lrat") (by native_decide)

/-- `R₃(58x + 9y = 9z) = 199579`. -/
theorem rado3_58_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 9 199579 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 9 (199579 - 1) c) := by
  have hN : N3 58 9 = 199579 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 9 (by norm_num) (by norm_num) rcnf_unsat_58_9,
    rado3_lower 58 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
