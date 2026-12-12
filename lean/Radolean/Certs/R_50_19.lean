import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_19 : (rcnf 50 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_19.lrat") (by native_decide)

/-- `R₃(50x + 19y = 19z) = 129451`. -/
theorem rado3_50_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 19 129451 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 19 (129451 - 1) c) := by
  have hN : N3 50 19 = 129451 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 19 (by norm_num) (by norm_num) rcnf_unsat_50_19,
    rado3_lower 50 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
