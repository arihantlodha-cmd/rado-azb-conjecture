import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_28 : (rcnf 45 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_28.lrat") (by native_decide)

/-- `R₃(45x + 28y = 28z) = 95716`. -/
theorem rado3_45_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 28 95716 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 28 (95716 - 1) c) := by
  have hN : N3 45 28 = 95716 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 28 (by norm_num) (by norm_num) rcnf_unsat_45_28,
    rado3_lower 45 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
