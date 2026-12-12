import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_20 : (rcnf 41 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_20.lrat") (by native_decide)

/-- `R₃(41x + 20y = 20z) = 72284`. -/
theorem rado3_41_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 20 72284 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 20 (72284 - 1) c) := by
  have hN : N3 41 20 = 72284 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 20 (by norm_num) (by norm_num) rcnf_unsat_41_20,
    rado3_lower 41 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
