import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_6 : (rcnf 23 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_6.lrat") (by native_decide)

/-- `R₃(23x + 6y = 6z) = 12996`. -/
theorem rado3_23_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 6 12996 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 6 (12996 - 1) c) := by
  have hN : N3 23 6 = 12996 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 6 (by norm_num) (by norm_num) rcnf_unsat_23_6,
    rado3_lower 23 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
