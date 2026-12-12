import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_5 : (rcnf 72 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_5.lrat") (by native_decide)

/-- `R₃(72x + 5y = 5z) = 379225`. -/
theorem rado3_72_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 5 379225 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 5 (379225 - 1) c) := by
  have hN : N3 72 5 = 379225 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 5 (by norm_num) (by norm_num) rcnf_unsat_72_5,
    rado3_lower 72 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
