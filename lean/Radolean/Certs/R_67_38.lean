import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_38 : (rcnf 67 38).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_38.lrat") (by native_decide)

/-- `R₃(67x + 38y = 38z) = 310412`. -/
theorem rado3_67_38 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 38 310412 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 38 (310412 - 1) c) := by
  have hN : N3 67 38 = 310412 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 38 (by norm_num) (by norm_num) rcnf_unsat_67_38,
    rado3_lower 67 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
