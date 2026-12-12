import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_32 : (rcnf 53 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_32.lrat") (by native_decide)

/-- `R₃(53x + 32y = 32z) = 155132`. -/
theorem rado3_53_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 32 155132 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 32 (155132 - 1) c) := by
  have hN : N3 53 32 = 155132 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 32 (by norm_num) (by norm_num) rcnf_unsat_53_32,
    rado3_lower 53 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
