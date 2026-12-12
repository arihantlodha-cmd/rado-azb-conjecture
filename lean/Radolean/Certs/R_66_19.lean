import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_19 : (rcnf 66 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_19.lrat") (by native_decide)

/-- `R₃(66x + 19y = 19z) = 294427`. -/
theorem rado3_66_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 19 294427 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 19 (294427 - 1) c) := by
  have hN : N3 66 19 = 294427 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 19 (by norm_num) (by norm_num) rcnf_unsat_66_19,
    rado3_lower 66 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
