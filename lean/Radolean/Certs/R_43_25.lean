import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_25 : (rcnf 43 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_25.lrat") (by native_decide)

/-- `R₃(43x + 25y = 25z) = 83550`. -/
theorem rado3_43_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 25 83550 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 25 (83550 - 1) c) := by
  have hN : N3 43 25 = 83550 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 25 (by norm_num) (by norm_num) rcnf_unsat_43_25,
    rado3_lower 43 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
