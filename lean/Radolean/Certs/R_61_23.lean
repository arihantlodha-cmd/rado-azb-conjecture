import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_23 : (rcnf 61 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_23.lrat") (by native_decide)

/-- `R₃(61x + 23y = 23z) = 233570`. -/
theorem rado3_61_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 23 233570 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 23 (233570 - 1) c) := by
  have hN : N3 61 23 = 233570 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 23 (by norm_num) (by norm_num) rcnf_unsat_61_23,
    rado3_lower 61 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
