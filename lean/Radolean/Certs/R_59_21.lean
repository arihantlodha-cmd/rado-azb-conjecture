import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_21 : (rcnf 59 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_21.lrat") (by native_decide)

/-- `R₃(59x + 21y = 21z) = 211398`. -/
theorem rado3_59_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 21 211398 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 21 (211398 - 1) c) := by
  have hN : N3 59 21 = 211398 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 21 (by norm_num) (by norm_num) rcnf_unsat_59_21,
    rado3_lower 59 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
