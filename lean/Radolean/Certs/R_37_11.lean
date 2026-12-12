import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_11 : (rcnf 37 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_11.lrat") (by native_decide)

/-- `R₃(37x + 11y = 11z) = 52874`. -/
theorem rado3_37_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 11 52874 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 11 (52874 - 1) c) := by
  have hN : N3 37 11 = 52874 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 11 (by norm_num) (by norm_num) rcnf_unsat_37_11,
    rado3_lower 37 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
