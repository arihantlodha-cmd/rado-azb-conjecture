import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_22_13 : (rcnf 22 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_22_13.lrat") (by native_decide)

/-- `R₃(22x + 13y = 13z) = 11727`. -/
theorem rado3_22_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 22 13 11727 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 22 13 (11727 - 1) c) := by
  have hN : N3 22 13 = 11727 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 22 13 (by norm_num) (by norm_num) rcnf_unsat_22_13,
    rado3_lower 22 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
