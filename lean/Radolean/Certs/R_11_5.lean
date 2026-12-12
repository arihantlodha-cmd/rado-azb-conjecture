import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_11_5 : (rcnf 11 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_11_5.lrat") (by native_decide)

/-- `R₃(11x + 5y = 5z) = 1574`. -/
theorem rado3_11_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 11 5 1574 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 11 5 (1574 - 1) c) := by
  have hN : N3 11 5 = 1574 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 11 5 (by norm_num) (by norm_num) rcnf_unsat_11_5,
    rado3_lower 11 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
