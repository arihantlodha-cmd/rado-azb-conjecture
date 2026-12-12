import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_4 : (rcnf 41 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_4.lrat") (by native_decide)

/-- `R₃(41x + 4y = 4z) = 70972`. -/
theorem rado3_41_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 4 70972 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 4 (70972 - 1) c) := by
  have hN : N3 41 4 = 70972 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 4 (by norm_num) (by norm_num) rcnf_unsat_41_4,
    rado3_lower 41 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
