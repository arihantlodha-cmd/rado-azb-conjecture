import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_2 : (rcnf 51 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_2.lrat") (by native_decide)

/-- `R₃(51x + 2y = 2z) = 135508`. -/
theorem rado3_51_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 2 135508 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 2 (135508 - 1) c) := by
  have hN : N3 51 2 = 135508 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 2 (by norm_num) (by norm_num) rcnf_unsat_51_2,
    rado3_lower 51 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
