import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_12 : (rcnf 53 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_12.lrat") (by native_decide)

/-- `R₃(53x + 12y = 12z) = 153012`. -/
theorem rado3_53_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 12 153012 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 12 (153012 - 1) c) := by
  have hN : N3 53 12 = 153012 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 12 (by norm_num) (by norm_num) rcnf_unsat_53_12,
    rado3_lower 53 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
