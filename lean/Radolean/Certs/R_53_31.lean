import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_31 : (rcnf 53 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_31.lrat") (by native_decide)

/-- `R₃(53x + 31y = 31z) = 155026`. -/
theorem rado3_53_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 31 155026 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 31 (155026 - 1) c) := by
  have hN : N3 53 31 = 155026 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 31 (by norm_num) (by norm_num) rcnf_unsat_53_31,
    rado3_lower 53 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
