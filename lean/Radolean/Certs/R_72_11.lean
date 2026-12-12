import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_11 : (rcnf 72 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_11.lrat") (by native_decide)

/-- `R₃(72x + 11y = 11z) = 380089`. -/
theorem rado3_72_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 11 380089 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 11 (380089 - 1) c) := by
  have hN : N3 72 11 = 380089 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 11 (by norm_num) (by norm_num) rcnf_unsat_72_11,
    rado3_lower 72 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
