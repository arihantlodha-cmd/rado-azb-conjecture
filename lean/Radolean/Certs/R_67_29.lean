import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_29 : (rcnf 67 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_29.lrat") (by native_decide)

/-- `R₃(67x + 29y = 29z) = 309206`. -/
theorem rado3_67_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 29 309206 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 29 (309206 - 1) c) := by
  have hN : N3 67 29 = 309206 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 29 (by norm_num) (by norm_num) rcnf_unsat_67_29,
    rado3_lower 67 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
