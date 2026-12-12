import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_9 : (rcnf 50 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_9.lrat") (by native_decide)

/-- `R₃(50x + 9y = 9z) = 128451`. -/
theorem rado3_50_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 9 128451 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 9 (128451 - 1) c) := by
  have hN : N3 50 9 = 128451 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 9 (by norm_num) (by norm_num) rcnf_unsat_50_9,
    rado3_lower 50 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
