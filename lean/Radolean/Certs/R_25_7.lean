import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_7 : (rcnf 25 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_7.lrat") (by native_decide)

/-- `R₃(25x + 7y = 7z) = 16626`. -/
theorem rado3_25_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 7 16626 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 7 (16626 - 1) c) := by
  have hN : N3 25 7 = 16626 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 7 (by norm_num) (by norm_num) rcnf_unsat_25_7,
    rado3_lower 25 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
