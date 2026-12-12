import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_13 : (rcnf 45 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_13.lrat") (by native_decide)

/-- `R₃(45x + 13y = 13z) = 94366`. -/
theorem rado3_45_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 13 94366 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 13 (94366 - 1) c) := by
  have hN : N3 45 13 = 94366 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 13 (by norm_num) (by norm_num) rcnf_unsat_45_13,
    rado3_lower 45 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
