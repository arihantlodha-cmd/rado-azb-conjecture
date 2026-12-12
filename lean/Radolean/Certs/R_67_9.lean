import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_9 : (rcnf 67 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_9.lrat") (by native_decide)

/-- `R₃(67x + 9y = 9z) = 306526`. -/
theorem rado3_67_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 9 306526 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 9 (306526 - 1) c) := by
  have hN : N3 67 9 = 306526 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 9 (by norm_num) (by norm_num) rcnf_unsat_67_9,
    rado3_lower 67 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
