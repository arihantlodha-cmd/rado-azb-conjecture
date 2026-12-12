import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_17 : (rcnf 27 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_17.lrat") (by native_decide)

/-- `R₃(27x + 17y = 17z) = 21358`. -/
theorem rado3_27_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 17 21358 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 17 (21358 - 1) c) := by
  have hN : N3 27 17 = 21358 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 17 (by norm_num) (by norm_num) rcnf_unsat_27_17,
    rado3_lower 27 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
