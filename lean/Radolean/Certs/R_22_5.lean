import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_22_5 : (rcnf 22 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_22_5.lrat") (by native_decide)

/-- `R₃(22x + 5y = 5z) = 11375`. -/
theorem rado3_22_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 22 5 11375 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 22 5 (11375 - 1) c) := by
  have hN : N3 22 5 = 11375 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 22 5 (by norm_num) (by norm_num) rcnf_unsat_22_5,
    rado3_lower 22 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
