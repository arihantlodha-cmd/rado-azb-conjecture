import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_14 : (rcnf 65 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_14.lrat") (by native_decide)

/-- `R₃(65x + 14y = 14z) = 280736`. -/
theorem rado3_65_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 14 280736 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 14 (280736 - 1) c) := by
  have hN : N3 65 14 = 280736 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 14 (by norm_num) (by norm_num) rcnf_unsat_65_14,
    rado3_lower 65 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
