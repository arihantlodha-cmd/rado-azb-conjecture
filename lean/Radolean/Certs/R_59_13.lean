import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_13 : (rcnf 59 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_13.lrat") (by native_decide)

/-- `R₃(59x + 13y = 13z) = 210454`. -/
theorem rado3_59_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 13 210454 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 13 (210454 - 1) c) := by
  have hN : N3 59 13 = 210454 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 13 (by norm_num) (by norm_num) rcnf_unsat_59_13,
    rado3_lower 59 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
