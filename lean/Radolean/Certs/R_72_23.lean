import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_23 : (rcnf 72 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_23.lrat") (by native_decide)

/-- `R₃(72x + 23y = 23z) = 381817`. -/
theorem rado3_72_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 23 381817 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 23 (381817 - 1) c) := by
  have hN : N3 72 23 = 381817 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 23 (by norm_num) (by norm_num) rcnf_unsat_72_23,
    rado3_lower 72 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
