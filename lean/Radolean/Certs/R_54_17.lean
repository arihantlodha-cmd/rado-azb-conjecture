import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_54_17 : (rcnf 54 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_54_17.lrat") (by native_decide)

/-- `R₃(54x + 17y = 17z) = 162271`. -/
theorem rado3_54_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 54 17 162271 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 54 17 (162271 - 1) c) := by
  have hN : N3 54 17 = 162271 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 54 17 (by norm_num) (by norm_num) rcnf_unsat_54_17,
    rado3_lower 54 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
