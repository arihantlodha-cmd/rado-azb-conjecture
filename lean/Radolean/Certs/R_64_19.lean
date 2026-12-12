import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_19 : (rcnf 64 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_19.lrat") (by native_decide)

/-- `R₃(64x + 19y = 19z) = 268737`. -/
theorem rado3_64_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 19 268737 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 19 (268737 - 1) c) := by
  have hN : N3 64 19 = 268737 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 19 (by norm_num) (by norm_num) rcnf_unsat_64_19,
    rado3_lower 64 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
