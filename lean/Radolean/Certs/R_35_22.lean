import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_22 : (rcnf 35 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_22.lrat") (by native_decide)

/-- `R₃(35x + 22y = 22z) = 45676`. -/
theorem rado3_35_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 22 45676 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 22 (45676 - 1) c) := by
  have hN : N3 35 22 = 45676 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 22 (by norm_num) (by norm_num) rcnf_unsat_35_22,
    rado3_lower 35 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
