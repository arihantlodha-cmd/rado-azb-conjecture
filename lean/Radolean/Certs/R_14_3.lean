import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_14_3 : (rcnf 14 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_14_3.lrat") (by native_decide)

/-- `R₃(14x + 3y = 3z) = 3039`. -/
theorem rado3_14_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 14 3 3039 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 14 3 (3039 - 1) c) := by
  have hN : N3 14 3 = 3039 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 14 3 (by norm_num) (by norm_num) rcnf_unsat_14_3,
    rado3_lower 14 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
