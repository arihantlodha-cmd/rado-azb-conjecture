import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_5 : (rcnf 58 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_5.lrat") (by native_decide)

/-- `R₃(58x + 5y = 5z) = 199115`. -/
theorem rado3_58_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 5 199115 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 5 (199115 - 1) c) := by
  have hN : N3 58 5 = 199115 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 5 (by norm_num) (by norm_num) rcnf_unsat_58_5,
    rado3_lower 58 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
