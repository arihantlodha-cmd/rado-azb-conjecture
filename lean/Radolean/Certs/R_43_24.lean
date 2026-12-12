import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_24 : (rcnf 43 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_24.lrat") (by native_decide)

/-- `R₃(43x + 24y = 24z) = 83464`. -/
theorem rado3_43_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 24 83464 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 24 (83464 - 1) c) := by
  have hN : N3 43 24 = 83464 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 24 (by norm_num) (by norm_num) rcnf_unsat_43_24,
    rado3_lower 43 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
