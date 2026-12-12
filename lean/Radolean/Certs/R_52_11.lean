import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_11 : (rcnf 52 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_11.lrat") (by native_decide)

/-- `R₃(52x + 11y = 11z) = 144509`. -/
theorem rado3_52_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 11 144509 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 11 (144509 - 1) c) := by
  have hN : N3 52 11 = 144509 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 11 (by norm_num) (by norm_num) rcnf_unsat_52_11,
    rado3_lower 52 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
