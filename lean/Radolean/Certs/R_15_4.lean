import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_15_4 : (rcnf 15 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_15_4.lrat") (by native_decide)

/-- `R₃(15x + 4y = 4z) = 3736`. -/
theorem rado3_15_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 15 4 3736 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 15 4 (3736 - 1) c) := by
  have hN : N3 15 4 = 3736 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 15 4 (by norm_num) (by norm_num) rcnf_unsat_15_4,
    rado3_lower 15 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
