import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_2 : (rcnf 21 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_2.lrat") (by native_decide)

/-- `R₃(21x + 2y = 2z) = 9808`. -/
theorem rado3_21_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 2 9808 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 2 (9808 - 1) c) := by
  have hN : N3 21 2 = 9808 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 2 (by norm_num) (by norm_num) rcnf_unsat_21_2,
    rado3_lower 21 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
