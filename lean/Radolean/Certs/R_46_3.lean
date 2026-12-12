import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_3 : (rcnf 46 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_3.lrat") (by native_decide)

/-- `R₃(46x + 3y = 3z) = 99775`. -/
theorem rado3_46_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 3 99775 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 3 (99775 - 1) c) := by
  have hN : N3 46 3 = 99775 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 3 (by norm_num) (by norm_num) rcnf_unsat_46_3,
    rado3_lower 46 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
