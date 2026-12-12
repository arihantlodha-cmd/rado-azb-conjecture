import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_17 : (rcnf 32 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_17.lrat") (by native_decide)

/-- `R₃(32x + 17y = 17z) = 34913`. -/
theorem rado3_32_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 17 34913 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 17 (34913 - 1) c) := by
  have hN : N3 32 17 = 34913 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 17 (by norm_num) (by norm_num) rcnf_unsat_32_17,
    rado3_lower 32 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
