import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_11 : (rcnf 43 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_11.lrat") (by native_decide)

/-- `R₃(43x + 11y = 11z) = 82346`. -/
theorem rado3_43_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 11 82346 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 11 (82346 - 1) c) := by
  have hN : N3 43 11 = 82346 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 11 (by norm_num) (by norm_num) rcnf_unsat_43_11,
    rado3_lower 43 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
