import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_19 : (rcnf 41 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_19.lrat") (by native_decide)

/-- `R₃(41x + 19y = 19z) = 72202`. -/
theorem rado3_41_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 19 72202 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 19 (72202 - 1) c) := by
  have hN : N3 41 19 = 72202 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 19 (by norm_num) (by norm_num) rcnf_unsat_41_19,
    rado3_lower 41 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
