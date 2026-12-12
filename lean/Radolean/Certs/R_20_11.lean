import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_20_11 : (rcnf 20 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_20_11.lrat") (by native_decide)

/-- `R₃(20x + 11y = 11z) = 8861`. -/
theorem rado3_20_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 20 11 8861 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 20 11 (8861 - 1) c) := by
  have hN : N3 20 11 = 8861 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 20 11 (by norm_num) (by norm_num) rcnf_unsat_20_11,
    rado3_lower 20 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
