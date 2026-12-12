import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_2 : (rcnf 49 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_2.lrat") (by native_decide)

/-- `R₃(49x + 2y = 2z) = 120296`. -/
theorem rado3_49_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 2 120296 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 2 (120296 - 1) c) := by
  have hN : N3 49 2 = 120296 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 2 (by norm_num) (by norm_num) rcnf_unsat_49_2,
    rado3_lower 49 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
