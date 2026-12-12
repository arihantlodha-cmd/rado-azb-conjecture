import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_11 : (rcnf 53 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_11.lrat") (by native_decide)

/-- `R₃(53x + 11y = 11z) = 152906`. -/
theorem rado3_53_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 11 152906 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 11 (152906 - 1) c) := by
  have hN : N3 53 11 = 152906 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 11 (by norm_num) (by norm_num) rcnf_unsat_53_11,
    rado3_lower 53 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
