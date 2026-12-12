import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_9 : (rcnf 52 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_9.lrat") (by native_decide)

/-- `R₃(52x + 9y = 9z) = 144301`. -/
theorem rado3_52_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 9 144301 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 9 (144301 - 1) c) := by
  have hN : N3 52 9 = 144301 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 9 (by norm_num) (by norm_num) rcnf_unsat_52_9,
    rado3_lower 52 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
