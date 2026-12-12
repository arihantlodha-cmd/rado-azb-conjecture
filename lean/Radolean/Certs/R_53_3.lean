import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_3 : (rcnf 53 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_3.lrat") (by native_decide)

/-- `R₃(53x + 3y = 3z) = 152058`. -/
theorem rado3_53_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 3 152058 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 3 (152058 - 1) c) := by
  have hN : N3 53 3 = 152058 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 3 (by norm_num) (by norm_num) rcnf_unsat_53_3,
    rado3_lower 53 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
