import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_6 : (rcnf 49 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_6.lrat") (by native_decide)

/-- `R₃(49x + 6y = 6z) = 120688`. -/
theorem rado3_49_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 6 120688 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 6 (120688 - 1) c) := by
  have hN : N3 49 6 = 120688 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 6 (by norm_num) (by norm_num) rcnf_unsat_49_6,
    rado3_lower 49 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
