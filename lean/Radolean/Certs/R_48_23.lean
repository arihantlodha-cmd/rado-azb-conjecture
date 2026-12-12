import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_48_23 : (rcnf 48 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_48_23.lrat") (by native_decide)

/-- `R₃(48x + 23y = 23z) = 115153`. -/
theorem rado3_48_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 48 23 115153 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 48 23 (115153 - 1) c) := by
  have hN : N3 48 23 = 115153 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 48 23 (by norm_num) (by norm_num) rcnf_unsat_48_23,
    rado3_lower 48 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
