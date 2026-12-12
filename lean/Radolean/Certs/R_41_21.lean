import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_21 : (rcnf 41 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_21.lrat") (by native_decide)

/-- `R₃(41x + 21y = 21z) = 72366`. -/
theorem rado3_41_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 21 72366 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 21 (72366 - 1) c) := by
  have hN : N3 41 21 = 72366 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 21 (by norm_num) (by norm_num) rcnf_unsat_41_21,
    rado3_lower 41 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
