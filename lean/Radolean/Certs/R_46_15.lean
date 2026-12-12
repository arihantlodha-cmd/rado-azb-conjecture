import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_15 : (rcnf 46 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_15.lrat") (by native_decide)

/-- `R₃(46x + 15y = 15z) = 100879`. -/
theorem rado3_46_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 15 100879 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 15 (100879 - 1) c) := by
  have hN : N3 46 15 = 100879 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 15 (by norm_num) (by norm_num) rcnf_unsat_46_15,
    rado3_lower 46 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
