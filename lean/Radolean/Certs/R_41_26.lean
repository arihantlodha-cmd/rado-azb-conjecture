import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_26 : (rcnf 41 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_26.lrat") (by native_decide)

/-- `R₃(41x + 26y = 26z) = 72776`. -/
theorem rado3_41_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 26 72776 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 26 (72776 - 1) c) := by
  have hN : N3 41 26 = 72776 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 26 (by norm_num) (by norm_num) rcnf_unsat_41_26,
    rado3_lower 41 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
