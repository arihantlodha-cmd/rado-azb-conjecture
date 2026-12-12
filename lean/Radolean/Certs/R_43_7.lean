import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_7 : (rcnf 43 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_7.lrat") (by native_decide)

/-- `R₃(43x + 7y = 7z) = 82002`. -/
theorem rado3_43_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 7 82002 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 7 (82002 - 1) c) := by
  have hN : N3 43 7 = 82002 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 7 (by norm_num) (by norm_num) rcnf_unsat_43_7,
    rado3_lower 43 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
