import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_15 : (rcnf 43 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_15.lrat") (by native_decide)

/-- `R₃(43x + 15y = 15z) = 82690`. -/
theorem rado3_43_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 15 82690 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 15 (82690 - 1) c) := by
  have hN : N3 43 15 = 82690 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 15 (by norm_num) (by norm_num) rcnf_unsat_43_15,
    rado3_lower 43 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
