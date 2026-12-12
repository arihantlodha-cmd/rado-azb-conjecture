import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_7 : (rcnf 54 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_7.lrat") (by native_decide)

/-- `R₃(54x + 7y = 7z) = 161191`. -/
theorem rado3_54_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 7 161191 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 7 (161191 - 1) c) := by
  have hN : N3 54 7 = 161191 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 7 (by norm_num) (by norm_num) rcnf_unsat_54_7,
    rado3_lower 54 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
