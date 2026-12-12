import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_7 : (rcnf 72 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_7.lrat") (by native_decide)

/-- `R₃(72x + 7y = 7z) = 379513`. -/
theorem rado3_72_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 7 379513 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 7 (379513 - 1) c) := by
  have hN : N3 72 7 = 379513 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 7 (by norm_num) (by norm_num) rcnf_unsat_72_7,
    rado3_lower 72 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
