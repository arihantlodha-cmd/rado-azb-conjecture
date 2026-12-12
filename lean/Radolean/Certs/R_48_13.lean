import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_48_13 : (rcnf 48 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_48_13.lrat") (by native_decide)

/-- `R₃(48x + 13y = 13z) = 114193`. -/
theorem rado3_48_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 48 13 114193 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 48 13 (114193 - 1) c) := by
  have hN : N3 48 13 = 114193 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 48 13 (by norm_num) (by norm_num) rcnf_unsat_48_13,
    rado3_lower 48 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
