import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_24_11 : (rcnf 24 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_24_11.lrat") (by native_decide)

/-- `R₃(24x + 11y = 11z) = 14953`. -/
theorem rado3_24_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 24 11 14953 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 24 11 (14953 - 1) c) := by
  have hN : N3 24 11 = 14953 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 24 11 (by norm_num) (by norm_num) rcnf_unsat_24_11,
    rado3_lower 24 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
