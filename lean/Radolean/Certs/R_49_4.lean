import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_4 : (rcnf 49 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_4.lrat") (by native_decide)

/-- `R₃(49x + 4y = 4z) = 120492`. -/
theorem rado3_49_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 4 120492 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 4 (120492 - 1) c) := by
  have hN : N3 49 4 = 120492 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 4 (by norm_num) (by norm_num) rcnf_unsat_49_4,
    rado3_lower 49 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
