import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_22 : (rcnf 51 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_22.lrat") (by native_decide)

/-- `R₃(51x + 22y = 22z) = 137548`. -/
theorem rado3_51_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 22 137548 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 22 (137548 - 1) c) := by
  have hN : N3 51 22 = 137548 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 22 (by norm_num) (by norm_num) rcnf_unsat_51_22,
    rado3_lower 51 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
