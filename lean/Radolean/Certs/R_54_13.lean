import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_13 : (rcnf 54 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_13.lrat") (by native_decide)

/-- `R₃(54x + 13y = 13z) = 161839`. -/
theorem rado3_54_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 13 161839 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 13 (161839 - 1) c) := by
  have hN : N3 54 13 = 161839 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 13 (by norm_num) (by norm_num) rcnf_unsat_54_13,
    rado3_lower 54 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
