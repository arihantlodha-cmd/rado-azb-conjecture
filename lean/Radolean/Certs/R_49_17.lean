import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_17 : (rcnf 49 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_17.lrat") (by native_decide)

/-- `R₃(49x + 17y = 17z) = 121766`. -/
theorem rado3_49_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 17 121766 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 17 (121766 - 1) c) := by
  have hN : N3 49 17 = 121766 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 17 (by norm_num) (by norm_num) rcnf_unsat_49_17,
    rado3_lower 49 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
