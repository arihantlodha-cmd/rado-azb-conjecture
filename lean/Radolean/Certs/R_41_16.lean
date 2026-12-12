import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_16 : (rcnf 41 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_16.lrat") (by native_decide)

/-- `R₃(41x + 16y = 16z) = 71956`. -/
theorem rado3_41_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 16 71956 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 16 (71956 - 1) c) := by
  have hN : N3 41 16 = 71956 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 16 (by norm_num) (by norm_num) rcnf_unsat_41_16,
    rado3_lower 41 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
