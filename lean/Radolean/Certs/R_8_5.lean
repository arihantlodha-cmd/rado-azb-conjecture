import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_8_5 : (rcnf 8 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_8_5.lrat") (by native_decide)

/-- `R₃(8x + 5y = 5z) = 665`. -/
theorem rado3_8_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 8 5 665 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 8 5 (665 - 1) c) := by
  have hN : N3 8 5 = 665 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 8 5 (by norm_num) (by norm_num) rcnf_unsat_8_5,
    rado3_lower 8 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
