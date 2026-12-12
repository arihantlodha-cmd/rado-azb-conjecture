import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_6 : (rcnf 13 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_6.lrat") (by native_decide)

/-- `R₃(13x + 6y = 6z) = 2536`. -/
theorem rado3_13_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 6 2536 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 6 (2536 - 1) c) := by
  have hN : N3 13 6 = 2536 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 6 (by norm_num) (by norm_num) rcnf_unsat_13_6,
    rado3_lower 13 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
