import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_19 : (rcnf 45 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_19.lrat") (by native_decide)

/-- `R₃(45x + 19y = 19z) = 94906`. -/
theorem rado3_45_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 19 94906 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 19 (94906 - 1) c) := by
  have hN : N3 45 19 = 94906 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 19 (by norm_num) (by norm_num) rcnf_unsat_45_19,
    rado3_lower 45 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
