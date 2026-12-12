import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_2 : (rcnf 17 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_2.lrat") (by native_decide)

/-- `R₃(17x + 2y = 2z) = 5288`. -/
theorem rado3_17_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 2 5288 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 2 (5288 - 1) c) := by
  have hN : N3 17 2 = 5288 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 2 (by norm_num) (by norm_num) rcnf_unsat_17_2,
    rado3_lower 17 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
