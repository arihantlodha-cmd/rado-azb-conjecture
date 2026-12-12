import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_30 : (rcnf 49 30).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_30.lrat") (by native_decide)

/-- `R₃(49x + 30y = 30z) = 123040`. -/
theorem rado3_49_30 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 30 123040 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 30 (123040 - 1) c) := by
  have hN : N3 49 30 = 123040 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 30 (by norm_num) (by norm_num) rcnf_unsat_49_30,
    rado3_lower 49 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
