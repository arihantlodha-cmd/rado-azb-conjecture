import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_23 : (rcnf 38 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_23.lrat") (by native_decide)

/-- `R₃(38x + 23y = 23z) = 58103`. -/
theorem rado3_38_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 23 58103 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 23 (58103 - 1) c) := by
  have hN : N3 38 23 = 58103 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 23 (by norm_num) (by norm_num) rcnf_unsat_38_23,
    rado3_lower 38 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
