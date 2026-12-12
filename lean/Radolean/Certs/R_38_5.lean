import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_5 : (rcnf 38 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_5.lrat") (by native_decide)

/-- `R₃(38x + 5y = 5z) = 56735`. -/
theorem rado3_38_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 5 56735 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 5 (56735 - 1) c) := by
  have hN : N3 38 5 = 56735 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 5 (by norm_num) (by norm_num) rcnf_unsat_38_5,
    rado3_lower 38 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
