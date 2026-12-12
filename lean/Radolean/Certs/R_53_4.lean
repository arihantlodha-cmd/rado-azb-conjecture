import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_4 : (rcnf 53 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_4.lrat") (by native_decide)

/-- `R₃(53x + 4y = 4z) = 152164`. -/
theorem rado3_53_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 4 152164 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 4 (152164 - 1) c) := by
  have hN : N3 53 4 = 152164 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 4 (by norm_num) (by norm_num) rcnf_unsat_53_4,
    rado3_lower 53 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
