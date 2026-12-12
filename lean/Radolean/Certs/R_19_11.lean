import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_11 : (rcnf 19 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_11.lrat") (by native_decide)

/-- `R₃(19x + 11y = 11z) = 7658`. -/
theorem rado3_19_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 11 7658 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 11 (7658 - 1) c) := by
  have hN : N3 19 11 = 7658 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 11 (by norm_num) (by norm_num) rcnf_unsat_19_11,
    rado3_lower 19 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
