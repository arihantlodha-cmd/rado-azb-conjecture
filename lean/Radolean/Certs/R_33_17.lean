import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_17 : (rcnf 33 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_17.lrat") (by native_decide)

/-- `R₃(33x + 17y = 17z) = 38182`. -/
theorem rado3_33_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 17 38182 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 17 (38182 - 1) c) := by
  have hN : N3 33 17 = 38182 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 17 (by norm_num) (by norm_num) rcnf_unsat_33_17,
    rado3_lower 33 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
