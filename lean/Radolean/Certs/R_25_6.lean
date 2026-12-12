import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_6 : (rcnf 25 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_6.lrat") (by native_decide)

/-- `R₃(25x + 6y = 6z) = 16576`. -/
theorem rado3_25_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 6 16576 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 6 (16576 - 1) c) := by
  have hN : N3 25 6 = 16576 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 6 (by norm_num) (by norm_num) rcnf_unsat_25_6,
    rado3_lower 25 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
