import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_22 : (rcnf 61 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_22.lrat") (by native_decide)

/-- `R₃(61x + 22y = 22z) = 233448`. -/
theorem rado3_61_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 22 233448 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 22 (233448 - 1) c) := by
  have hN : N3 61 22 = 233448 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 22 (by norm_num) (by norm_num) rcnf_unsat_61_22,
    rado3_lower 61 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
