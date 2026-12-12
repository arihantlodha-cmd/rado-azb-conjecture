import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_13 : (rcnf 43 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_13.lrat") (by native_decide)

/-- `R₃(43x + 13y = 13z) = 82518`. -/
theorem rado3_43_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 13 82518 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 13 (82518 - 1) c) := by
  have hN : N3 43 13 = 82518 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 13 (by norm_num) (by norm_num) rcnf_unsat_43_13,
    rado3_lower 43 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
