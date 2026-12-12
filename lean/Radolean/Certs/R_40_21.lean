import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_21 : (rcnf 40 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_21.lrat") (by native_decide)

/-- `R₃(40x + 21y = 21z) = 67321`. -/
theorem rado3_40_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 21 67321 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 21 (67321 - 1) c) := by
  have hN : N3 40 21 = 67321 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 21 (by norm_num) (by norm_num) rcnf_unsat_40_21,
    rado3_lower 40 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
