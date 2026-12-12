import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_29 : (rcnf 53 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_29.lrat") (by native_decide)

/-- `R₃(53x + 29y = 29z) = 154814`. -/
theorem rado3_53_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 29 154814 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 29 (154814 - 1) c) := by
  have hN : N3 53 29 = 154814 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 29 (by norm_num) (by norm_num) rcnf_unsat_53_29,
    rado3_lower 53 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
