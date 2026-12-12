import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_25 : (rcnf 67 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_25.lrat") (by native_decide)

/-- `R₃(67x + 25y = 25z) = 308670`. -/
theorem rado3_67_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 25 308670 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 25 (308670 - 1) c) := by
  have hN : N3 67 25 = 308670 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 25 (by norm_num) (by norm_num) rcnf_unsat_67_25,
    rado3_lower 67 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
