import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_9 : (rcnf 17 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_9.lrat") (by native_decide)

/-- `R₃(17x + 9y = 9z) = 5526`. -/
theorem rado3_17_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 9 5526 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 9 (5526 - 1) c) := by
  have hN : N3 17 9 = 5526 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 9 (by norm_num) (by norm_num) rcnf_unsat_17_9,
    rado3_lower 17 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
