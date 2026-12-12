import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_16 : (rcnf 67 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_16.lrat") (by native_decide)

/-- `R₃(67x + 16y = 16z) = 307464`. -/
theorem rado3_67_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 16 307464 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 16 (307464 - 1) c) := by
  have hN : N3 67 16 = 307464 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 16 (by norm_num) (by norm_num) rcnf_unsat_67_16,
    rado3_lower 67 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
