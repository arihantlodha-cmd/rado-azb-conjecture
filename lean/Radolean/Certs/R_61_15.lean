import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_15 : (rcnf 61 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_15.lrat") (by native_decide)

/-- `R₃(61x + 15y = 15z) = 232594`. -/
theorem rado3_61_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 15 232594 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 15 (232594 - 1) c) := by
  have hN : N3 61 15 = 232594 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 15 (by norm_num) (by norm_num) rcnf_unsat_61_15,
    rado3_lower 61 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
