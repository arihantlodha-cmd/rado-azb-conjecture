import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_19 : (rcnf 43 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_19.lrat") (by native_decide)

/-- `R₃(43x + 19y = 19z) = 83034`. -/
theorem rado3_43_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 19 83034 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 19 (83034 - 1) c) := by
  have hN : N3 43 19 = 83034 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 19 (by norm_num) (by norm_num) rcnf_unsat_43_19,
    rado3_lower 43 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
