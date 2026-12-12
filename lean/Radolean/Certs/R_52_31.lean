import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_31 : (rcnf 52 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_31.lrat") (by native_decide)

/-- `R₃(52x + 31y = 31z) = 146589`. -/
theorem rado3_52_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 31 146589 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 31 (146589 - 1) c) := by
  have hN : N3 52 31 = 146589 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 31 (by norm_num) (by norm_num) rcnf_unsat_52_31,
    rado3_lower 52 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
