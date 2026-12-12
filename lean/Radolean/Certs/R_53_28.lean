import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_28 : (rcnf 53 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_28.lrat") (by native_decide)

/-- `R₃(53x + 28y = 28z) = 154708`. -/
theorem rado3_53_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 28 154708 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 28 (154708 - 1) c) := by
  have hN : N3 53 28 = 154708 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 28 (by norm_num) (by norm_num) rcnf_unsat_53_28,
    rado3_lower 53 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
