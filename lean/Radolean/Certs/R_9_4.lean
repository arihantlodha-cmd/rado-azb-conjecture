import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_9_4 : (rcnf 9 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_9_4.lrat") (by native_decide)

/-- `R₃(9x + 4y = 4z) = 892`. -/
theorem rado3_9_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 9 4 892 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 9 4 (892 - 1) c) := by
  have hN : N3 9 4 = 892 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 9 4 (by norm_num) (by norm_num) rcnf_unsat_9_4,
    rado3_lower 9 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
