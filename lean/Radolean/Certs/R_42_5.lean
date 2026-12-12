import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_42_5 : (rcnf 42 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_42_5.lrat") (by native_decide)

/-- `R₃(42x + 5y = 5z) = 76315`. -/
theorem rado3_42_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 42 5 76315 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 42 5 (76315 - 1) c) := by
  have hN : N3 42 5 = 76315 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 42 5 (by norm_num) (by norm_num) rcnf_unsat_42_5,
    rado3_lower 42 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
