import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_30 : (rcnf 67 30).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_30.lrat") (by native_decide)

/-- `R₃(67x + 30y = 30z) = 309340`. -/
theorem rado3_67_30 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 30 309340 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 30 (309340 - 1) c) := by
  have hN : N3 67 30 = 309340 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 30 (by norm_num) (by norm_num) rcnf_unsat_67_30,
    rado3_lower 67 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
