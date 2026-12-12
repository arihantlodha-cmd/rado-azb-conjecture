import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_20 : (rcnf 33 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_20.lrat") (by native_decide)

/-- `R₃(33x + 20y = 20z) = 38380`. -/
theorem rado3_33_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 20 38380 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 20 (38380 - 1) c) := by
  have hN : N3 33 20 = 38380 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 20 (by norm_num) (by norm_num) rcnf_unsat_33_20,
    rado3_lower 33 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
