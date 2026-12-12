import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_23 : (rcnf 53 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_23.lrat") (by native_decide)

/-- `R₃(53x + 23y = 23z) = 154178`. -/
theorem rado3_53_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 23 154178 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 23 (154178 - 1) c) := by
  have hN : N3 53 23 = 154178 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 23 (by norm_num) (by norm_num) rcnf_unsat_53_23,
    rado3_lower 53 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
