import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_42_25 : (rcnf 42 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_42_25.lrat") (by native_decide)

/-- `R₃(42x + 25y = 25z) = 77995`. -/
theorem rado3_42_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 42 25 77995 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 42 25 (77995 - 1) c) := by
  have hN : N3 42 25 = 77995 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 42 25 (by norm_num) (by norm_num) rcnf_unsat_42_25,
    rado3_lower 42 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
