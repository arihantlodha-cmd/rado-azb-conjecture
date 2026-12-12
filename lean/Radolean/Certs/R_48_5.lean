import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_48_5 : (rcnf 48 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_48_5.lrat") (by native_decide)

/-- `R₃(48x + 5y = 5z) = 113425`. -/
theorem rado3_48_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 48 5 113425 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 48 5 (113425 - 1) c) := by
  have hN : N3 48 5 = 113425 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 48 5 (by norm_num) (by norm_num) rcnf_unsat_48_5,
    rado3_lower 48 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
