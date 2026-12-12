import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_11 : (rcnf 17 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_11.lrat") (by native_decide)

/-- `R₃(17x + 11y = 11z) = 5594`. -/
theorem rado3_17_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 11 5594 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 11 (5594 - 1) c) := by
  have hN : N3 17 11 = 5594 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 11 (by norm_num) (by norm_num) rcnf_unsat_17_11,
    rado3_lower 17 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
