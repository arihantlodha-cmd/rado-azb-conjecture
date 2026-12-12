import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_5 : (rcnf 52 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_5.lrat") (by native_decide)

/-- `R₃(52x + 5y = 5z) = 143885`. -/
theorem rado3_52_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 5 143885 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 5 (143885 - 1) c) := by
  have hN : N3 52 5 = 143885 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 5 (by norm_num) (by norm_num) rcnf_unsat_52_5,
    rado3_lower 52 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
