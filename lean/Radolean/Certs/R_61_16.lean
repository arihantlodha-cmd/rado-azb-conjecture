import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_16 : (rcnf 61 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_16.lrat") (by native_decide)

/-- `R₃(61x + 16y = 16z) = 232716`. -/
theorem rado3_61_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 16 232716 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 16 (232716 - 1) c) := by
  have hN : N3 61 16 = 232716 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 16 (by norm_num) (by norm_num) rcnf_unsat_61_16,
    rado3_lower 61 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
