import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_28_13 : (rcnf 28 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_28_13.lrat") (by native_decide)

/-- `R₃(28x + 13y = 13z) = 23493`. -/
theorem rado3_28_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 28 13 23493 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 28 13 (23493 - 1) c) := by
  have hN : N3 28 13 = 23493 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 28 13 (by norm_num) (by norm_num) rcnf_unsat_28_13,
    rado3_lower 28 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
