import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_23 : (rcnf 45 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_23.lrat") (by native_decide)

/-- `R₃(45x + 23y = 23z) = 95266`. -/
theorem rado3_45_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 23 95266 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 23 (95266 - 1) c) := by
  have hN : N3 45 23 = 95266 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 23 (by norm_num) (by norm_num) rcnf_unsat_45_23,
    rado3_lower 45 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
