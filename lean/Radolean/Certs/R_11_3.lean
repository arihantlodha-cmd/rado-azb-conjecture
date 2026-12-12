import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_11_3 : (rcnf 11 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_11_3.lrat") (by native_decide)

/-- `R₃(11x + 3y = 3z) = 1530`. -/
theorem rado3_11_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 11 3 1530 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 11 3 (1530 - 1) c) := by
  have hN : N3 11 3 = 1530 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 11 3 (by norm_num) (by norm_num) rcnf_unsat_11_3,
    rado3_lower 11 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
