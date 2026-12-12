import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_20 : (rcnf 59 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_20.lrat") (by native_decide)

/-- `R₃(59x + 20y = 20z) = 211280`. -/
theorem rado3_59_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 20 211280 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 20 (211280 - 1) c) := by
  have hN : N3 59 20 = 211280 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 20 (by norm_num) (by norm_num) rcnf_unsat_59_20,
    rado3_lower 59 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
