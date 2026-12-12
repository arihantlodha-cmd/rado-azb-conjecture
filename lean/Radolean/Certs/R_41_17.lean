import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_41_17 : (rcnf 41 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_41_17.lrat") (by native_decide)

/-- `R₃(41x + 17y = 17z) = 72038`. -/
theorem rado3_41_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 41 17 72038 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 41 17 (72038 - 1) c) := by
  have hN : N3 41 17 = 72038 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 41 17 (by norm_num) (by norm_num) rcnf_unsat_41_17,
    rado3_lower 41 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
