import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_24 : (rcnf 41 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_24.lrat") (by native_decide)

/-- `R₃(41x + 24y = 24z) = 72612`. -/
theorem rado3_41_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 24 72612 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 24 (72612 - 1) c) := by
  have hN : N3 41 24 = 72612 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 24 (by norm_num) (by norm_num) rcnf_unsat_41_24,
    rado3_lower 41 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
