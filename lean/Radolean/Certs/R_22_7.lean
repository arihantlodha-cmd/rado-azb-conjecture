import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_22_7 : (rcnf 22 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_22_7.lrat") (by native_decide)

/-- `R₃(22x + 7y = 7z) = 11463`. -/
theorem rado3_22_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 22 7 11463 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 22 7 (11463 - 1) c) := by
  have hN : N3 22 7 = 11463 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 22 7 (by norm_num) (by norm_num) rcnf_unsat_22_7,
    rado3_lower 22 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
