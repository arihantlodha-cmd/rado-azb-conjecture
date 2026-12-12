import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_17 : (rcnf 43 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_17.lrat") (by native_decide)

/-- `R₃(43x + 17y = 17z) = 82862`. -/
theorem rado3_43_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 17 82862 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 17 (82862 - 1) c) := by
  have hN : N3 43 17 = 82862 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 17 (by norm_num) (by norm_num) rcnf_unsat_43_17,
    rado3_lower 43 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
