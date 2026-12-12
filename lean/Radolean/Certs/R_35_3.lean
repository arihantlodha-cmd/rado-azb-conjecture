import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_3 : (rcnf 35 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_3.lrat") (by native_decide)

/-- `R₃(35x + 3y = 3z) = 44346`. -/
theorem rado3_35_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 3 44346 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 3 (44346 - 1) c) := by
  have hN : N3 35 3 = 44346 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 3 (by norm_num) (by norm_num) rcnf_unsat_35_3,
    rado3_lower 35 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
