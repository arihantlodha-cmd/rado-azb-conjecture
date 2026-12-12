import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_13 : (rcnf 56 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_13.lrat") (by native_decide)

/-- `R₃(56x + 13y = 13z) = 180265`. -/
theorem rado3_56_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 13 180265 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 13 (180265 - 1) c) := by
  have hN : N3 56 13 = 180265 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 13 (by norm_num) (by norm_num) rcnf_unsat_56_13,
    rado3_lower 56 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
