import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_3 : (rcnf 32 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_3.lrat") (by native_decide)

/-- `R₃(32x + 3y = 3z) = 34017`. -/
theorem rado3_32_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 3 34017 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 3 (34017 - 1) c) := by
  have hN : N3 32 3 = 34017 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 3 (by norm_num) (by norm_num) rcnf_unsat_32_3,
    rado3_lower 32 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
