import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_10 : (rcnf 33 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_10.lrat") (by native_decide)

/-- `R₃(33x + 10y = 10z) = 37720`. -/
theorem rado3_33_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 10 37720 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 10 (37720 - 1) c) := by
  have hN : N3 33 10 = 37720 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 10 (by norm_num) (by norm_num) rcnf_unsat_33_10,
    rado3_lower 33 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
