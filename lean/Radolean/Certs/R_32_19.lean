import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_32_19 : (rcnf 32 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_32_19.lrat") (by native_decide)

/-- `R₃(32x + 19y = 19z) = 35041`. -/
theorem rado3_32_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 32 19 35041 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 32 19 (35041 - 1) c) := by
  have hN : N3 32 19 = 35041 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 32 19 (by norm_num) (by norm_num) rcnf_unsat_32_19,
    rado3_lower 32 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
