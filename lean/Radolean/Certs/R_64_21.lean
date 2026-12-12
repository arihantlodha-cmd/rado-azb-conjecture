import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_21 : (rcnf 64 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_21.lrat") (by native_decide)

/-- `R₃(64x + 21y = 21z) = 268993`. -/
theorem rado3_64_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 21 268993 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 21 (268993 - 1) c) := by
  have hN : N3 64 21 = 268993 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 21 (by norm_num) (by norm_num) rcnf_unsat_64_21,
    rado3_lower 64 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
