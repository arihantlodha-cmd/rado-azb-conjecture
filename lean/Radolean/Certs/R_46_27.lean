import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_27 : (rcnf 46 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_27.lrat") (by native_decide)

/-- `R₃(46x + 27y = 27z) = 101983`. -/
theorem rado3_46_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 27 101983 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 27 (101983 - 1) c) := by
  have hN : N3 46 27 = 101983 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 27 (by norm_num) (by norm_num) rcnf_unsat_46_27,
    rado3_lower 46 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
