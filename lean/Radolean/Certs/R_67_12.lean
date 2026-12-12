import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_12 : (rcnf 67 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_12.lrat") (by native_decide)

/-- `R₃(67x + 12y = 12z) = 306928`. -/
theorem rado3_67_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 12 306928 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 12 (306928 - 1) c) := by
  have hN : N3 67 12 = 306928 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 12 (by norm_num) (by norm_num) rcnf_unsat_67_12,
    rado3_lower 67 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
