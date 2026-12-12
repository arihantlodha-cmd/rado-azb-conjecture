import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_17 : (rcnf 59 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_17.lrat") (by native_decide)

/-- `R₃(59x + 17y = 17z) = 210926`. -/
theorem rado3_59_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 17 210926 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 17 (210926 - 1) c) := by
  have hN : N3 59 17 = 210926 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 17 (by norm_num) (by norm_num) rcnf_unsat_59_17,
    rado3_lower 59 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
