import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_3 : (rcnf 38 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_3.lrat") (by native_decide)

/-- `R₃(38x + 3y = 3z) = 56583`. -/
theorem rado3_38_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 3 56583 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 3 (56583 - 1) c) := by
  have hN : N3 38 3 = 56583 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 3 (by norm_num) (by norm_num) rcnf_unsat_38_3,
    rado3_lower 38 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
