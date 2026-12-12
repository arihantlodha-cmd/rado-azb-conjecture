import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_11 : (rcnf 27 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_11.lrat") (by native_decide)

/-- `R₃(27x + 11y = 11z) = 21034`. -/
theorem rado3_27_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 11 21034 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 11 (21034 - 1) c) := by
  have hN : N3 27 11 = 21034 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 11 (by norm_num) (by norm_num) rcnf_unsat_27_11,
    rado3_lower 27 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
