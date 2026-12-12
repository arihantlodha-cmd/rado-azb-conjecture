import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_8 : (rcnf 43 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_8.lrat") (by native_decide)

/-- `R₃(43x + 8y = 8z) = 82088`. -/
theorem rado3_43_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 8 82088 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 8 (82088 - 1) c) := by
  have hN : N3 43 8 = 82088 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 8 (by norm_num) (by norm_num) rcnf_unsat_43_8,
    rado3_lower 43 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
