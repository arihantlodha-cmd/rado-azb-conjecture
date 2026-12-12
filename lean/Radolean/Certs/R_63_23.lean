import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_23 : (rcnf 63 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_23.lrat") (by native_decide)

/-- `R₃(63x + 23y = 23z) = 256978`. -/
theorem rado3_63_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 23 256978 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 23 (256978 - 1) c) := by
  have hN : N3 63 23 = 256978 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 23 (by norm_num) (by norm_num) rcnf_unsat_63_23,
    rado3_lower 63 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
