import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_17 : (rcnf 52 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_17.lrat") (by native_decide)

/-- `R₃(52x + 17y = 17z) = 145133`. -/
theorem rado3_52_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 17 145133 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 17 (145133 - 1) c) := by
  have hN : N3 52 17 = 145133 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 17 (by norm_num) (by norm_num) rcnf_unsat_52_17,
    rado3_lower 52 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
