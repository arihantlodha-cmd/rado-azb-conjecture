import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_29 : (rcnf 52 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_29.lrat") (by native_decide)

/-- `R₃(52x + 29y = 29z) = 146381`. -/
theorem rado3_52_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 29 146381 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 29 (146381 - 1) c) := by
  have hN : N3 52 29 = 146381 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 29 (by norm_num) (by norm_num) rcnf_unsat_52_29,
    rado3_lower 52 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
