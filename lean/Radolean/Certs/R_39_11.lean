import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_11 : (rcnf 39 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_11.lrat") (by native_decide)

/-- `R₃(39x + 11y = 11z) = 61738`. -/
theorem rado3_39_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 11 61738 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 11 (61738 - 1) c) := by
  have hN : N3 39 11 = 61738 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 11 (by norm_num) (by norm_num) rcnf_unsat_39_11,
    rado3_lower 39 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
