import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_23 : (rcnf 67 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_23.lrat") (by native_decide)

/-- `R₃(67x + 23y = 23z) = 308402`. -/
theorem rado3_67_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 23 308402 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 23 (308402 - 1) c) := by
  have hN : N3 67 23 = 308402 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 23 (by norm_num) (by norm_num) rcnf_unsat_67_23,
    rado3_lower 67 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
