import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_19 : (rcnf 34 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_19.lrat") (by native_decide)

/-- `R₃(34x + 19y = 19z) = 41787`. -/
theorem rado3_34_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 19 41787 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 19 (41787 - 1) c) := by
  have hN : N3 34 19 = 41787 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 19 (by norm_num) (by norm_num) rcnf_unsat_34_19,
    rado3_lower 34 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
