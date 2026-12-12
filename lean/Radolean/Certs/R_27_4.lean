import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_4 : (rcnf 27 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_4.lrat") (by native_decide)

/-- `R₃(27x + 4y = 4z) = 20656`. -/
theorem rado3_27_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 4 20656 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 4 (20656 - 1) c) := by
  have hN : N3 27 4 = 20656 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 4 (by norm_num) (by norm_num) rcnf_unsat_27_4,
    rado3_lower 27 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
