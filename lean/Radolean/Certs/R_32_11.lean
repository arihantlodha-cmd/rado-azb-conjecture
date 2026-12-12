import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_11 : (rcnf 32 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_11.lrat") (by native_decide)

/-- `R₃(32x + 11y = 11z) = 34529`. -/
theorem rado3_32_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 11 34529 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 11 (34529 - 1) c) := by
  have hN : N3 32 11 = 34529 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 11 (by norm_num) (by norm_num) rcnf_unsat_32_11,
    rado3_lower 32 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
