import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_7_2 : (rcnf 7 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_7_2.lrat") (by native_decide)

/-- `R₃(7x + 2y = 2z) = 428`. -/
theorem rado3_7_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 7 2 428 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 7 2 (428 - 1) c) := by
  have hN : N3 7 2 = 428 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 7 2 (by norm_num) (by norm_num) rcnf_unsat_7_2,
    rado3_lower 7 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
