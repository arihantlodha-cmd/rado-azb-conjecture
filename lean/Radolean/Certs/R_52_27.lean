import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_52_27 : (rcnf 52 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_52_27.lrat") (by native_decide)

/-- `R₃(52x + 27y = 27z) = 146173`. -/
theorem rado3_52_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 52 27 146173 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 52 27 (146173 - 1) c) := by
  have hN : N3 52 27 = 146173 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 52 27 (by norm_num) (by norm_num) rcnf_unsat_52_27,
    rado3_lower 52 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
