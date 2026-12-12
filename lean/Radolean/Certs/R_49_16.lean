import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_16 : (rcnf 49 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_16.lrat") (by native_decide)

/-- `R₃(49x + 16y = 16z) = 121668`. -/
theorem rado3_49_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 16 121668 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 16 (121668 - 1) c) := by
  have hN : N3 49 16 = 121668 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 16 (by norm_num) (by norm_num) rcnf_unsat_49_16,
    rado3_lower 49 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
