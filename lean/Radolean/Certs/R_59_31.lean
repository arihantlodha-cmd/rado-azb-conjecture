import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_31 : (rcnf 59 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_31.lrat") (by native_decide)

/-- `R₃(59x + 31y = 31z) = 212578`. -/
theorem rado3_59_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 31 212578 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 31 (212578 - 1) c) := by
  have hN : N3 59 31 = 212578 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 31 (by norm_num) (by norm_num) rcnf_unsat_59_31,
    rado3_lower 59 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
