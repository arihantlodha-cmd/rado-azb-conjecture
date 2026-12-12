import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_14 : (rcnf 67 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_14.lrat") (by native_decide)

/-- `R₃(67x + 14y = 14z) = 307196`. -/
theorem rado3_67_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 14 307196 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 14 (307196 - 1) c) := by
  have hN : N3 67 14 = 307196 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 14 (by norm_num) (by norm_num) rcnf_unsat_67_14,
    rado3_lower 67 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
