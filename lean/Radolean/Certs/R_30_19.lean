import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_30_19 : (rcnf 30 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_30_19.lrat") (by native_decide)

/-- `R₃(30x + 19y = 19z) = 29071`. -/
theorem rado3_30_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 30 19 29071 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 30 19 (29071 - 1) c) := by
  have hN : N3 30 19 = 29071 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 30 19 (by norm_num) (by norm_num) rcnf_unsat_30_19,
    rado3_lower 30 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
