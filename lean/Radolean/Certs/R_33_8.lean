import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_8 : (rcnf 33 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_8.lrat") (by native_decide)

/-- `R₃(33x + 8y = 8z) = 37588`. -/
theorem rado3_33_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 8 37588 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 8 (37588 - 1) c) := by
  have hN : N3 33 8 = 37588 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 8 (by norm_num) (by norm_num) rcnf_unsat_33_8,
    rado3_lower 33 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
