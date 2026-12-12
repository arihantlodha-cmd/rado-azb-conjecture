import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_5 : (rcnf 66 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_5.lrat") (by native_decide)

/-- `R₃(66x + 5y = 5z) = 292579`. -/
theorem rado3_66_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 5 292579 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 5 (292579 - 1) c) := by
  have hN : N3 66 5 = 292579 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 5 (by norm_num) (by norm_num) rcnf_unsat_66_5,
    rado3_lower 66 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
