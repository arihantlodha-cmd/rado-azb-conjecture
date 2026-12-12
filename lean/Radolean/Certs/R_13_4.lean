import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_4 : (rcnf 13 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_4.lrat") (by native_decide)

/-- `R₃(13x + 4y = 4z) = 2484`. -/
theorem rado3_13_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 4 2484 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 4 (2484 - 1) c) := by
  have hN : N3 13 4 = 2484 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 4 (by norm_num) (by norm_num) rcnf_unsat_13_4,
    rado3_lower 13 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
