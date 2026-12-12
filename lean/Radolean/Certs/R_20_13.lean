import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_20_13 : (rcnf 20 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_20_13.lrat") (by native_decide)

/-- `R₃(20x + 13y = 13z) = 8941`. -/
theorem rado3_20_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 20 13 8941 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 20 13 (8941 - 1) c) := by
  have hN : N3 20 13 = 8941 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 20 13 (by norm_num) (by norm_num) rcnf_unsat_20_13,
    rado3_lower 20 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
