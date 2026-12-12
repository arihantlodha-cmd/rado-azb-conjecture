import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_9 : (rcnf 32 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_9.lrat") (by native_decide)

/-- `R₃(32x + 9y = 9z) = 34401`. -/
theorem rado3_32_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 9 34401 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 9 (34401 - 1) c) := by
  have hN : N3 32 9 = 34401 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 9 (by norm_num) (by norm_num) rcnf_unsat_32_9,
    rado3_lower 32 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
