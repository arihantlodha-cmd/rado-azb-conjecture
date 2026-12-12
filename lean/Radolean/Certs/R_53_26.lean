import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_26 : (rcnf 53 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_26.lrat") (by native_decide)

/-- `R₃(53x + 26y = 26z) = 154496`. -/
theorem rado3_53_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 26 154496 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 26 (154496 - 1) c) := by
  have hN : N3 53 26 = 154496 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 26 (by norm_num) (by norm_num) rcnf_unsat_53_26,
    rado3_lower 53 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
