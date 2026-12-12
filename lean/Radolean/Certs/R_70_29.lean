import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_29 : (rcnf 70 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_29.lrat") (by native_decide)

/-- `R₃(70x + 29y = 29z) = 352031`. -/
theorem rado3_70_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 29 352031 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 29 (352031 - 1) c) := by
  have hN : N3 70 29 = 352031 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 29 (by norm_num) (by norm_num) rcnf_unsat_70_29,
    rado3_lower 70 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
