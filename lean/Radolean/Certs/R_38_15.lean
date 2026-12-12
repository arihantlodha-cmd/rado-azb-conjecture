import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_15 : (rcnf 38 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_15.lrat") (by native_decide)

/-- `R₃(38x + 15y = 15z) = 57495`. -/
theorem rado3_38_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 15 57495 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 15 (57495 - 1) c) := by
  have hN : N3 38 15 = 57495 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 15 (by norm_num) (by norm_num) rcnf_unsat_38_15,
    rado3_lower 38 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
