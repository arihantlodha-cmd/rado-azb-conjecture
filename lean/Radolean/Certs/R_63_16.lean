import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_16 : (rcnf 63 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_16.lrat") (by native_decide)

/-- `R₃(63x + 16y = 16z) = 256096`. -/
theorem rado3_63_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 16 256096 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 16 (256096 - 1) c) := by
  have hN : N3 63 16 = 256096 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 16 (by norm_num) (by norm_num) rcnf_unsat_63_16,
    rado3_lower 63 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
