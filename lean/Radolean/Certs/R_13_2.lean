import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_13_2 : (rcnf 13 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_13_2.lrat") (by native_decide)

/-- `R₃(13x + 2y = 2z) = 2432`. -/
theorem rado3_13_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 13 2 2432 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 13 2 (2432 - 1) c) := by
  have hN : N3 13 2 = 2432 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 13 2 (by norm_num) (by norm_num) rcnf_unsat_13_2,
    rado3_lower 13 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
