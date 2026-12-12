import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_13 : (rcnf 36 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_13.lrat") (by native_decide)

/-- `R₃(36x + 13y = 13z) = 48925`. -/
theorem rado3_36_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 13 48925 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 13 (48925 - 1) c) := by
  have hN : N3 36 13 = 48925 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 13 (by norm_num) (by norm_num) rcnf_unsat_36_13,
    rado3_lower 36 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
