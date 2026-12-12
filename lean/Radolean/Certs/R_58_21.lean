import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_21 : (rcnf 58 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_21.lrat") (by native_decide)

/-- `R₃(58x + 21y = 21z) = 200971`. -/
theorem rado3_58_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 21 200971 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 21 (200971 - 1) c) := by
  have hN : N3 58 21 = 200971 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 21 (by norm_num) (by norm_num) rcnf_unsat_58_21,
    rado3_lower 58 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
