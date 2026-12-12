import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_33 : (rcnf 58 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_33.lrat") (by native_decide)

/-- `R₃(58x + 33y = 33z) = 202363`. -/
theorem rado3_58_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 33 202363 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 33 (202363 - 1) c) := by
  have hN : N3 58 33 = 202363 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 33 (by norm_num) (by norm_num) rcnf_unsat_58_33,
    rado3_lower 58 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
