import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_4 : (rcnf 61 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_4.lrat") (by native_decide)

/-- `R₃(61x + 4y = 4z) = 231252`. -/
theorem rado3_61_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 4 231252 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 4 (231252 - 1) c) := by
  have hN : N3 61 4 = 231252 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 4 (by norm_num) (by norm_num) rcnf_unsat_61_4,
    rado3_lower 61 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
