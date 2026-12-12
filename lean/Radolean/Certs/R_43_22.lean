import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_22 : (rcnf 43 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_22.lrat") (by native_decide)

/-- `R₃(43x + 22y = 22z) = 83292`. -/
theorem rado3_43_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 22 83292 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 22 (83292 - 1) c) := by
  have hN : N3 43 22 = 83292 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 22 (by norm_num) (by norm_num) rcnf_unsat_43_22,
    rado3_lower 43 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
