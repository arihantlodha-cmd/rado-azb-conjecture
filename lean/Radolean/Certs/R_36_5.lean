import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_36_5 : (rcnf 36 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_36_5.lrat") (by native_decide)

/-- `R₃(36x + 5y = 5z) = 48349`. -/
theorem rado3_36_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 36 5 48349 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 36 5 (48349 - 1) c) := by
  have hN : N3 36 5 = 48349 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 36 5 (by norm_num) (by norm_num) rcnf_unsat_36_5,
    rado3_lower 36 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
