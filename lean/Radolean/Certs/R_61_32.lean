import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_32 : (rcnf 61 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_32.lrat") (by native_decide)

/-- `R₃(61x + 32y = 32z) = 234668`. -/
theorem rado3_61_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 32 234668 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 32 (234668 - 1) c) := by
  have hN : N3 61 32 = 234668 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 32 (by norm_num) (by norm_num) rcnf_unsat_61_32,
    rado3_lower 61 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
