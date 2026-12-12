import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_16 : (rcnf 43 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_16.lrat") (by native_decide)

/-- `R₃(43x + 16y = 16z) = 82776`. -/
theorem rado3_43_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 16 82776 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 16 (82776 - 1) c) := by
  have hN : N3 43 16 = 82776 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 16 (by norm_num) (by norm_num) rcnf_unsat_43_16,
    rado3_lower 43 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
