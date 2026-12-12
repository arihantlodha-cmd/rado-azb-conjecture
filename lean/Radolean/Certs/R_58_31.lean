import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_31 : (rcnf 58 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_31.lrat") (by native_decide)

/-- `R₃(58x + 31y = 31z) = 202131`. -/
theorem rado3_58_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 31 202131 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 31 (202131 - 1) c) := by
  have hN : N3 58 31 = 202131 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 31 (by norm_num) (by norm_num) rcnf_unsat_58_31,
    rado3_lower 58 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
