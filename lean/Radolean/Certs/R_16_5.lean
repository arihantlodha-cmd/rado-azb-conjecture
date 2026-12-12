import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_16_5 : (rcnf 16 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_16_5.lrat") (by native_decide)

/-- `R₃(16x + 5y = 5z) = 4529`. -/
theorem rado3_16_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 16 5 4529 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 16 5 (4529 - 1) c) := by
  have hN : N3 16 5 = 4529 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 16 5 (by norm_num) (by norm_num) rcnf_unsat_16_5,
    rado3_lower 16 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
