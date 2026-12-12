import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_9 : (rcnf 25 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_9.lrat") (by native_decide)

/-- `R₃(25x + 9y = 9z) = 16726`. -/
theorem rado3_25_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 9 16726 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 9 (16726 - 1) c) := by
  have hN : N3 25 9 = 16726 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 9 (by norm_num) (by norm_num) rcnf_unsat_25_9,
    rado3_lower 25 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
