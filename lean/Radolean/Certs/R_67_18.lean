import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_18 : (rcnf 67 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_18.lrat") (by native_decide)

/-- `R₃(67x + 18y = 18z) = 307732`. -/
theorem rado3_67_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 18 307732 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 18 (307732 - 1) c) := by
  have hN : N3 67 18 = 307732 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 18 (by norm_num) (by norm_num) rcnf_unsat_67_18,
    rado3_lower 67 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
