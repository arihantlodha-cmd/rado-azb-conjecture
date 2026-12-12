import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_12 : (rcnf 49 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_12.lrat") (by native_decide)

/-- `R₃(49x + 12y = 12z) = 121276`. -/
theorem rado3_49_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 12 121276 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 12 (121276 - 1) c) := by
  have hN : N3 49 12 = 121276 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 12 (by norm_num) (by norm_num) rcnf_unsat_49_12,
    rado3_lower 49 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
