import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_22 : (rcnf 49 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_22.lrat") (by native_decide)

/-- `R₃(49x + 22y = 22z) = 122256`. -/
theorem rado3_49_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 22 122256 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 22 (122256 - 1) c) := by
  have hN : N3 49 22 = 122256 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 22 (by norm_num) (by norm_num) rcnf_unsat_49_22,
    rado3_lower 49 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
