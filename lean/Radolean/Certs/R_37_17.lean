import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_17 : (rcnf 37 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_17.lrat") (by native_decide)

/-- `R₃(37x + 17y = 17z) = 53318`. -/
theorem rado3_37_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 17 53318 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 17 (53318 - 1) c) := by
  have hN : N3 37 17 = 53318 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 17 (by norm_num) (by norm_num) rcnf_unsat_37_17,
    rado3_lower 37 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
