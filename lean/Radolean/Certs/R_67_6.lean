import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_6 : (rcnf 67 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_6.lrat") (by native_decide)

/-- `R₃(67x + 6y = 6z) = 306124`. -/
theorem rado3_67_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 6 306124 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 6 (306124 - 1) c) := by
  have hN : N3 67 6 = 306124 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 6 (by norm_num) (by norm_num) rcnf_unsat_67_6,
    rado3_lower 67 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
