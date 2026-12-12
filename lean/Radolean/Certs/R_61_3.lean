import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_3 : (rcnf 61 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_3.lrat") (by native_decide)

/-- `R₃(61x + 3y = 3z) = 231130`. -/
theorem rado3_61_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 3 231130 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 3 (231130 - 1) c) := by
  have hN : N3 61 3 = 231130 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 3 (by norm_num) (by norm_num) rcnf_unsat_61_3,
    rado3_lower 61 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
