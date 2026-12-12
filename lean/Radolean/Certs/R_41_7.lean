import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_7 : (rcnf 41 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_7.lrat") (by native_decide)

/-- `R₃(41x + 7y = 7z) = 71218`. -/
theorem rado3_41_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 7 71218 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 7 (71218 - 1) c) := by
  have hN : N3 41 7 = 71218 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 7 (by norm_num) (by norm_num) rcnf_unsat_41_7,
    rado3_lower 41 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
