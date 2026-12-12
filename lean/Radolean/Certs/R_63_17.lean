import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_17 : (rcnf 63 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_17.lrat") (by native_decide)

/-- `R₃(63x + 17y = 17z) = 256222`. -/
theorem rado3_63_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 17 256222 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 17 (256222 - 1) c) := by
  have hN : N3 63 17 = 256222 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 17 (by norm_num) (by norm_num) rcnf_unsat_63_17,
    rado3_lower 63 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
