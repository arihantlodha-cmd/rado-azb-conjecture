import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_43 : (rcnf 70 43).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_43.lrat") (by native_decide)

/-- `R₃(70x + 43y = 43z) = 353991`. -/
theorem rado3_70_43 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 43 353991 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 43 (353991 - 1) c) := by
  have hN : N3 70 43 = 353991 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 43 (by norm_num) (by norm_num) rcnf_unsat_70_43,
    rado3_lower 70 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
