import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_24 : (rcnf 61 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_24.lrat") (by native_decide)

/-- `R₃(61x + 24y = 24z) = 233692`. -/
theorem rado3_61_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 24 233692 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 24 (233692 - 1) c) := by
  have hN : N3 61 24 = 233692 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 24 (by norm_num) (by norm_num) rcnf_unsat_61_24,
    rado3_lower 61 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
