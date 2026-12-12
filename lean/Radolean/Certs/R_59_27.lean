import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_27 : (rcnf 59 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_27.lrat") (by native_decide)

/-- `R₃(59x + 27y = 27z) = 212106`. -/
theorem rado3_59_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 27 212106 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 27 (212106 - 1) c) := by
  have hN : N3 59 27 = 212106 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 27 (by norm_num) (by norm_num) rcnf_unsat_59_27,
    rado3_lower 59 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
