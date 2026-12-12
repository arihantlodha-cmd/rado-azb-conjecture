import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_23_4 : (rcnf 23 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_23_4.lrat") (by native_decide)

/-- `R₃(23x + 4y = 4z) = 12904`. -/
theorem rado3_23_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 23 4 12904 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 23 4 (12904 - 1) c) := by
  have hN : N3 23 4 = 12904 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 23 4 (by norm_num) (by norm_num) rcnf_unsat_23_4,
    rado3_lower 23 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
