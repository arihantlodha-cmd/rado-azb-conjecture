import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_40 : (rcnf 67 40).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_40.lrat") (by native_decide)

/-- `R₃(67x + 40y = 40z) = 310680`. -/
theorem rado3_67_40 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 40 310680 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 40 (310680 - 1) c) := by
  have hN : N3 67 40 = 310680 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 40 (by norm_num) (by norm_num) rcnf_unsat_67_40,
    rado3_lower 67 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
