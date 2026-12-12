import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_4 : (rcnf 45 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_4.lrat") (by native_decide)

/-- `R₃(45x + 4y = 4z) = 93556`. -/
theorem rado3_45_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 4 93556 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 4 (93556 - 1) c) := by
  have hN : N3 45 4 = 93556 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 4 (by norm_num) (by norm_num) rcnf_unsat_45_4,
    rado3_lower 45 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
