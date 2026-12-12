import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_25 : (rcnf 61 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_25.lrat") (by native_decide)

/-- `R₃(61x + 25y = 25z) = 233814`. -/
theorem rado3_61_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 25 233814 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 25 (233814 - 1) c) := by
  have hN : N3 61 25 = 233814 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 25 (by norm_num) (by norm_num) rcnf_unsat_61_25,
    rado3_lower 61 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
