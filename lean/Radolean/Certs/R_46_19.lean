import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_46_19 : (rcnf 46 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_46_19.lrat") (by native_decide)

/-- `R₃(46x + 19y = 19z) = 101247`. -/
theorem rado3_46_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 46 19 101247 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 46 19 (101247 - 1) c) := by
  have hN : N3 46 19 = 101247 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 46 19 (by norm_num) (by norm_num) rcnf_unsat_46_19,
    rado3_lower 46 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
