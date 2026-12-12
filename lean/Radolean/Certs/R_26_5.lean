import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_26_5 : (rcnf 26 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_26_5.lrat") (by native_decide)

/-- `R₃(26x + 5y = 5z) = 18539`. -/
theorem rado3_26_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 26 5 18539 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 26 5 (18539 - 1) c) := by
  have hN : N3 26 5 = 18539 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 26 5 (by norm_num) (by norm_num) rcnf_unsat_26_5,
    rado3_lower 26 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
