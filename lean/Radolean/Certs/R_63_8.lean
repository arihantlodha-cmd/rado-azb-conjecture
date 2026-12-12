import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_8 : (rcnf 63 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_8.lrat") (by native_decide)

/-- `R₃(63x + 8y = 8z) = 255088`. -/
theorem rado3_63_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 8 255088 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 8 (255088 - 1) c) := by
  have hN : N3 63 8 = 255088 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 8 (by norm_num) (by norm_num) rcnf_unsat_63_8,
    rado3_lower 63 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
