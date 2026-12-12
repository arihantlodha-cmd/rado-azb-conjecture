import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_20_3 : (rcnf 20 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_20_3.lrat") (by native_decide)

/-- `R₃(20x + 3y = 3z) = 8541`. -/
theorem rado3_20_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 20 3 8541 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 20 3 (8541 - 1) c) := by
  have hN : N3 20 3 = 8541 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 20 3 (by norm_num) (by norm_num) rcnf_unsat_20_3,
    rado3_lower 20 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
