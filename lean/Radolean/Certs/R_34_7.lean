import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_34_7 : (rcnf 34 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_34_7.lrat") (by native_decide)

/-- `R₃(34x + 7y = 7z) = 40971`. -/
theorem rado3_34_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 34 7 40971 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 34 7 (40971 - 1) c) := by
  have hN : N3 34 7 = 40971 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 34 7 (by norm_num) (by norm_num) rcnf_unsat_34_7,
    rado3_lower 34 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
