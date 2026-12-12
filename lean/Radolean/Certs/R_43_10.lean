import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_10 : (rcnf 43 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_10.lrat") (by native_decide)

/-- `R₃(43x + 10y = 10z) = 82260`. -/
theorem rado3_43_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 10 82260 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 10 (82260 - 1) c) := by
  have hN : N3 43 10 = 82260 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 10 (by norm_num) (by norm_num) rcnf_unsat_43_10,
    rado3_lower 43 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
