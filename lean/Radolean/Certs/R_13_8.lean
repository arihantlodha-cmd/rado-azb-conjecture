import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_8 : (rcnf 13 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_8.lrat") (by native_decide)

/-- `R₃(13x + 8y = 8z) = 2588`. -/
theorem rado3_13_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 8 2588 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 8 (2588 - 1) c) := by
  have hN : N3 13 8 = 2588 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 8 (by norm_num) (by norm_num) rcnf_unsat_13_8,
    rado3_lower 13 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
