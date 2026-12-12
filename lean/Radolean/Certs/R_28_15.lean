import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_15 : (rcnf 28 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_15.lrat") (by native_decide)

/-- `R₃(28x + 15y = 15z) = 23605`. -/
theorem rado3_28_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 15 23605 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 15 (23605 - 1) c) := by
  have hN : N3 28 15 = 23605 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 15 (by norm_num) (by norm_num) rcnf_unsat_28_15,
    rado3_lower 28 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
