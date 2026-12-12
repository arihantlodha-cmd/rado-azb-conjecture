import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_7 : (rcnf 29 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_7.lrat") (by native_decide)

/-- `R₃(29x + 7y = 7z) = 25666`. -/
theorem rado3_29_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 7 25666 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 7 (25666 - 1) c) := by
  have hN : N3 29 7 = 25666 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 7 (by norm_num) (by norm_num) rcnf_unsat_29_7,
    rado3_lower 29 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
