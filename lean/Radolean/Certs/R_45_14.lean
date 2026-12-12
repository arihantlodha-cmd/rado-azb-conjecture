import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_14 : (rcnf 45 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_14.lrat") (by native_decide)

/-- `R₃(45x + 14y = 14z) = 94456`. -/
theorem rado3_45_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 14 94456 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 14 (94456 - 1) c) := by
  have hN : N3 45 14 = 94456 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 14 (by norm_num) (by norm_num) rcnf_unsat_45_14,
    rado3_lower 45 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
