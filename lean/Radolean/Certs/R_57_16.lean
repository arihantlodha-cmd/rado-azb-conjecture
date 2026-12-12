import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_16 : (rcnf 57 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_16.lrat") (by native_decide)

/-- `R₃(57x + 16y = 16z) = 190324`. -/
theorem rado3_57_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 16 190324 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 16 (190324 - 1) c) := by
  have hN : N3 57 16 = 190324 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 16 (by norm_num) (by norm_num) rcnf_unsat_57_16,
    rado3_lower 57 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
