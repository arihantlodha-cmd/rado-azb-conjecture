import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_28 : (rcnf 61 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_28.lrat") (by native_decide)

/-- `R₃(61x + 28y = 28z) = 234180`. -/
theorem rado3_61_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 28 234180 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 28 (234180 - 1) c) := by
  have hN : N3 61 28 = 234180 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 28 (by norm_num) (by norm_num) rcnf_unsat_61_28,
    rado3_lower 61 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
