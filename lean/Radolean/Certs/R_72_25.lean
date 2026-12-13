import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_25 : (rcnf 72 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_25.lrat") (by native_decide)

/-- `R₃(72x + 25y = 25z) = 382105`. -/
theorem rado3_72_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 25 382105 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 25 (382105 - 1) c) := by
  have hN : N3 72 25 = 382105 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 25 (by norm_num) (by norm_num) rcnf_unsat_72_25,
    rado3_lower 72 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
