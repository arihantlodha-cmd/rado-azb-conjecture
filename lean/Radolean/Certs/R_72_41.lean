import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_41 : (rcnf 72 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_41.lrat") (by native_decide)

/-- `R₃(72x + 41y = 41z) = 384409`. -/
theorem rado3_72_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 41 384409 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 41 (384409 - 1) c) := by
  have hN : N3 72 41 = 384409 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 41 (by norm_num) (by norm_num) rcnf_unsat_72_41,
    rado3_lower 72 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
