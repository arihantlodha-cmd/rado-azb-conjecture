import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_11 : (rcnf 35 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_11.lrat") (by native_decide)

/-- `R₃(35x + 11y = 11z) = 44906`. -/
theorem rado3_35_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 11 44906 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 11 (44906 - 1) c) := by
  have hN : N3 35 11 = 44906 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 11 (by norm_num) (by norm_num) rcnf_unsat_35_11,
    rado3_lower 35 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
