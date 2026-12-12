import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_28 : (rcnf 57 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_28.lrat") (by native_decide)

/-- `R₃(57x + 28y = 28z) = 191692`. -/
theorem rado3_57_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 28 191692 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 28 (191692 - 1) c) := by
  have hN : N3 57 28 = 191692 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 28 (by norm_num) (by norm_num) rcnf_unsat_57_28,
    rado3_lower 57 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
