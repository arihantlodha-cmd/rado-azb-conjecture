import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_3 : (rcnf 49 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_3.lrat") (by native_decide)

/-- `R₃(49x + 3y = 3z) = 120394`. -/
theorem rado3_49_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 3 120394 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 3 (120394 - 1) c) := by
  have hN : N3 49 3 = 120394 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 3 (by norm_num) (by norm_num) rcnf_unsat_49_3,
    rado3_lower 49 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
