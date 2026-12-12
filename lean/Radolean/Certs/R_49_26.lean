import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_26 : (rcnf 49 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_26.lrat") (by native_decide)

/-- `R₃(49x + 26y = 26z) = 122648`. -/
theorem rado3_49_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 26 122648 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 26 (122648 - 1) c) := by
  have hN : N3 49 26 = 122648 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 26 (by norm_num) (by norm_num) rcnf_unsat_49_26,
    rado3_lower 49 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
