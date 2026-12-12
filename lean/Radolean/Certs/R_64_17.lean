import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_17 : (rcnf 64 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_17.lrat") (by native_decide)

/-- `R₃(64x + 17y = 17z) = 268481`. -/
theorem rado3_64_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 17 268481 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 17 (268481 - 1) c) := by
  have hN : N3 64 17 = 268481 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 17 (by norm_num) (by norm_num) rcnf_unsat_64_17,
    rado3_lower 64 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
