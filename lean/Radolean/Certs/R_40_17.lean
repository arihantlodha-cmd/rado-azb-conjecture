import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_17 : (rcnf 40 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_17.lrat") (by native_decide)

/-- `R₃(40x + 17y = 17z) = 67001`. -/
theorem rado3_40_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 17 67001 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 17 (67001 - 1) c) := by
  have hN : N3 40 17 = 67001 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 17 (by norm_num) (by norm_num) rcnf_unsat_40_17,
    rado3_lower 40 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
