import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_18 : (rcnf 41 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_18.lrat") (by native_decide)

/-- `R₃(41x + 18y = 18z) = 72120`. -/
theorem rado3_41_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 18 72120 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 18 (72120 - 1) c) := by
  have hN : N3 41 18 = 72120 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 18 (by norm_num) (by norm_num) rcnf_unsat_41_18,
    rado3_lower 41 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
