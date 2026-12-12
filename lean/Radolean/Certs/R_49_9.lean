import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_9 : (rcnf 49 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_9.lrat") (by native_decide)

/-- `R₃(49x + 9y = 9z) = 120982`. -/
theorem rado3_49_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 9 120982 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 9 (120982 - 1) c) := by
  have hN : N3 49 9 = 120982 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 9 (by norm_num) (by norm_num) rcnf_unsat_49_9,
    rado3_lower 49 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
