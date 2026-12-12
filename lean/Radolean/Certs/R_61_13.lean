import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_13 : (rcnf 61 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_13.lrat") (by native_decide)

/-- `R₃(61x + 13y = 13z) = 232350`. -/
theorem rado3_61_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 13 232350 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 13 (232350 - 1) c) := by
  have hN : N3 61 13 = 232350 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 13 (by norm_num) (by norm_num) rcnf_unsat_61_13,
    rado3_lower 61 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
