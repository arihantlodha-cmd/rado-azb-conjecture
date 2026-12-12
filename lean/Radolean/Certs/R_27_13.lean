import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_13 : (rcnf 27 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_13.lrat") (by native_decide)

/-- `R₃(27x + 13y = 13z) = 21142`. -/
theorem rado3_27_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 13 21142 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 13 (21142 - 1) c) := by
  have hN : N3 27 13 = 21142 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 13 (by norm_num) (by norm_num) rcnf_unsat_27_13,
    rado3_lower 27 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
