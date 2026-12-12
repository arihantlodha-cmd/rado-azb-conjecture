import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_9 : (rcnf 43 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_9.lrat") (by native_decide)

/-- `R₃(43x + 9y = 9z) = 82174`. -/
theorem rado3_43_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 9 82174 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 9 (82174 - 1) c) := by
  have hN : N3 43 9 = 82174 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 9 (by norm_num) (by norm_num) rcnf_unsat_43_9,
    rado3_lower 43 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
