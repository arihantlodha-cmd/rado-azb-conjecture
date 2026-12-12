import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_23 : (rcnf 64 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_23.lrat") (by native_decide)

/-- `R₃(64x + 23y = 23z) = 269249`. -/
theorem rado3_64_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 23 269249 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 23 (269249 - 1) c) := by
  have hN : N3 64 23 = 269249 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 23 (by norm_num) (by norm_num) rcnf_unsat_64_23,
    rado3_lower 64 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
