import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_17 : (rcnf 53 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_17.lrat") (by native_decide)

/-- `R₃(53x + 17y = 17z) = 153542`. -/
theorem rado3_53_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 17 153542 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 17 (153542 - 1) c) := by
  have hN : N3 53 17 = 153542 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 17 (by norm_num) (by norm_num) rcnf_unsat_53_17,
    rado3_lower 53 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
