import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_17 : (rcnf 46 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_17.lrat") (by native_decide)

/-- `R₃(46x + 17y = 17z) = 101063`. -/
theorem rado3_46_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 17 101063 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 17 (101063 - 1) c) := by
  have hN : N3 46 17 = 101063 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 17 (by norm_num) (by norm_num) rcnf_unsat_46_17,
    rado3_lower 46 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
