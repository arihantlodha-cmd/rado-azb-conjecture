import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_14 : (rcnf 43 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_14.lrat") (by native_decide)

/-- `R₃(43x + 14y = 14z) = 82604`. -/
theorem rado3_43_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 14 82604 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 14 (82604 - 1) c) := by
  have hN : N3 43 14 = 82604 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 14 (by norm_num) (by norm_num) rcnf_unsat_43_14,
    rado3_lower 43 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
