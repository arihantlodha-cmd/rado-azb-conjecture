import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_3 : (rcnf 43 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_3.lrat") (by native_decide)

/-- `R₃(43x + 3y = 3z) = 81658`. -/
theorem rado3_43_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 3 81658 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 3 (81658 - 1) c) := by
  have hN : N3 43 3 = 81658 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 3 (by norm_num) (by norm_num) rcnf_unsat_43_3,
    rado3_lower 43 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
