import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_23 : (rcnf 37 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_23.lrat") (by native_decide)

/-- `R₃(37x + 23y = 23z) = 53762`. -/
theorem rado3_37_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 23 53762 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 23 (53762 - 1) c) := by
  have hN : N3 37 23 = 53762 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 23 (by norm_num) (by norm_num) rcnf_unsat_37_23,
    rado3_lower 37 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
