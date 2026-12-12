import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_13 : (rcnf 44 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_13.lrat") (by native_decide)

/-- `R₃(44x + 13y = 13z) = 88309`. -/
theorem rado3_44_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 13 88309 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 13 (88309 - 1) c) := by
  have hN : N3 44 13 = 88309 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 13 (by norm_num) (by norm_num) rcnf_unsat_44_13,
    rado3_lower 44 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
