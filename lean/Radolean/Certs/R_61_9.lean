import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_9 : (rcnf 61 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_9.lrat") (by native_decide)

/-- `R₃(61x + 9y = 9z) = 231862`. -/
theorem rado3_61_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 9 231862 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 9 (231862 - 1) c) := by
  have hN : N3 61 9 = 231862 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 9 (by norm_num) (by norm_num) rcnf_unsat_61_9,
    rado3_lower 61 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
