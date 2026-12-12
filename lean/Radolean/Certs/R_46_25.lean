import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_25 : (rcnf 46 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_25.lrat") (by native_decide)

/-- `R₃(46x + 25y = 25z) = 101799`. -/
theorem rado3_46_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 25 101799 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 25 (101799 - 1) c) := by
  have hN : N3 46 25 = 101799 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 25 (by norm_num) (by norm_num) rcnf_unsat_46_25,
    rado3_lower 46 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
