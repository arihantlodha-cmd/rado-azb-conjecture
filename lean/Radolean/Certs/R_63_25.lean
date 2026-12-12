import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_25 : (rcnf 63 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_25.lrat") (by native_decide)

/-- `R₃(63x + 25y = 25z) = 257230`. -/
theorem rado3_63_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 25 257230 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 25 (257230 - 1) c) := by
  have hN : N3 63 25 = 257230 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 25 (by norm_num) (by norm_num) rcnf_unsat_63_25,
    rado3_lower 63 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
