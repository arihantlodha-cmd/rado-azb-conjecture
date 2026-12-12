import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_53_5 : (rcnf 53 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_53_5.lrat") (by native_decide)

/-- `R₃(53x + 5y = 5z) = 152270`. -/
theorem rado3_53_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 53 5 152270 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 53 5 (152270 - 1) c) := by
  have hN : N3 53 5 = 152270 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 53 5 (by norm_num) (by norm_num) rcnf_unsat_53_5,
    rado3_lower 53 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
