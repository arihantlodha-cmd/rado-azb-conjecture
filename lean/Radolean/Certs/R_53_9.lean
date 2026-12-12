import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_9 : (rcnf 53 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_9.lrat") (by native_decide)

/-- `R₃(53x + 9y = 9z) = 152694`. -/
theorem rado3_53_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 9 152694 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 9 (152694 - 1) c) := by
  have hN : N3 53 9 = 152694 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 9 (by norm_num) (by norm_num) rcnf_unsat_53_9,
    rado3_lower 53 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
