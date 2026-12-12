import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_56_5 : (rcnf 56 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_56_5.lrat") (by native_decide)

/-- `R₃(56x + 5y = 5z) = 179369`. -/
theorem rado3_56_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 56 5 179369 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 56 5 (179369 - 1) c) := by
  have hN : N3 56 5 = 179369 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 56 5 (by norm_num) (by norm_num) rcnf_unsat_56_5,
    rado3_lower 56 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
