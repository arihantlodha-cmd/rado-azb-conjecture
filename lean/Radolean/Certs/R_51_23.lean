import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_23 : (rcnf 51 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_23.lrat") (by native_decide)

/-- `R₃(51x + 23y = 23z) = 137650`. -/
theorem rado3_51_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 23 137650 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 23 (137650 - 1) c) := by
  have hN : N3 51 23 = 137650 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 23 (by norm_num) (by norm_num) rcnf_unsat_51_23,
    rado3_lower 51 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
