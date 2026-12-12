import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_23 : (rcnf 43 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_23.lrat") (by native_decide)

/-- `R₃(43x + 23y = 23z) = 83378`. -/
theorem rado3_43_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 23 83378 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 23 (83378 - 1) c) := by
  have hN : N3 43 23 = 83378 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 23 (by norm_num) (by norm_num) rcnf_unsat_43_23,
    rado3_lower 43 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
