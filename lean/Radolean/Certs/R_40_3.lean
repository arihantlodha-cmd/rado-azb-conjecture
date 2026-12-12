import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_3 : (rcnf 40 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_3.lrat") (by native_decide)

/-- `R₃(40x + 3y = 3z) = 65881`. -/
theorem rado3_40_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 3 65881 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 3 (65881 - 1) c) := by
  have hN : N3 40 3 = 65881 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 3 (by norm_num) (by norm_num) rcnf_unsat_40_3,
    rado3_lower 40 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
