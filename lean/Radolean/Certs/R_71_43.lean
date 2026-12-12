import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_43 : (rcnf 71 43).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_43.lrat") (by native_decide)

/-- `R₃(71x + 43y = 43z) = 369130`. -/
theorem rado3_71_43 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 43 369130 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 43 (369130 - 1) c) := by
  have hN : N3 71 43 = 369130 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 43 (by norm_num) (by norm_num) rcnf_unsat_71_43,
    rado3_lower 71 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
