import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_9 : (rcnf 44 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_9.lrat") (by native_decide)

/-- `R₃(44x + 9y = 9z) = 87957`. -/
theorem rado3_44_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 9 87957 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 9 (87957 - 1) c) := by
  have hN : N3 44 9 = 87957 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 9 (by norm_num) (by norm_num) rcnf_unsat_44_9,
    rado3_lower 44 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
