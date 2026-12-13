import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_29 : (rcnf 72 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_29.lrat") (by native_decide)

/-- `R₃(72x + 29y = 29z) = 382681`. -/
theorem rado3_72_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 29 382681 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 29 (382681 - 1) c) := by
  have hN : N3 72 29 = 382681 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 29 (by norm_num) (by norm_num) rcnf_unsat_72_29,
    rado3_lower 72 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
