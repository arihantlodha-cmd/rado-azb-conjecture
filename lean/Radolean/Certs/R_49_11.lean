import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_11 : (rcnf 49 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_11.lrat") (by native_decide)

/-- `R₃(49x + 11y = 11z) = 121178`. -/
theorem rado3_49_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 11 121178 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 11 (121178 - 1) c) := by
  have hN : N3 49 11 = 121178 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 11 (by norm_num) (by norm_num) rcnf_unsat_49_11,
    rado3_lower 49 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
