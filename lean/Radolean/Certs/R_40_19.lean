import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_19 : (rcnf 40 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_19.lrat") (by native_decide)

/-- `R₃(40x + 19y = 19z) = 67161`. -/
theorem rado3_40_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 19 67161 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 19 (67161 - 1) c) := by
  have hN : N3 40 19 = 67161 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 19 (by norm_num) (by norm_num) rcnf_unsat_40_19,
    rado3_lower 40 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
