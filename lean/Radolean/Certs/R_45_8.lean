import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_8 : (rcnf 45 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_8.lrat") (by native_decide)

/-- `R₃(45x + 8y = 8z) = 93916`. -/
theorem rado3_45_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 8 93916 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 8 (93916 - 1) c) := by
  have hN : N3 45 8 = 93916 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 8 (by norm_num) (by norm_num) rcnf_unsat_45_8,
    rado3_lower 45 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
