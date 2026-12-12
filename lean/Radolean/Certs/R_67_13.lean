import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_13 : (rcnf 67 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_13.lrat") (by native_decide)

/-- `R₃(67x + 13y = 13z) = 307062`. -/
theorem rado3_67_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 13 307062 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 13 (307062 - 1) c) := by
  have hN : N3 67 13 = 307062 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 13 (by norm_num) (by norm_num) rcnf_unsat_67_13,
    rado3_lower 67 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
