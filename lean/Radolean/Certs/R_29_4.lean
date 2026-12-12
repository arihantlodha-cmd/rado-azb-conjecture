import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_29_4 : (rcnf 29 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_29_4.lrat") (by native_decide)

/-- `R₃(29x + 4y = 4z) = 25492`. -/
theorem rado3_29_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 29 4 25492 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 29 4 (25492 - 1) c) := by
  have hN : N3 29 4 = 25492 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 29 4 (by norm_num) (by norm_num) rcnf_unsat_29_4,
    rado3_lower 29 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
