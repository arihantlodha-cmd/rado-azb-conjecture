import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_15 : (rcnf 56 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_15.lrat") (by native_decide)

/-- `R₃(56x + 15y = 15z) = 180489`. -/
theorem rado3_56_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 15 180489 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 15 (180489 - 1) c) := by
  have hN : N3 56 15 = 180489 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 15 (by norm_num) (by norm_num) rcnf_unsat_56_15,
    rado3_lower 56 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
