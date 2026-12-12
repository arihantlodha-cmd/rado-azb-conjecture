import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_9 : (rcnf 38 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_9.lrat") (by native_decide)

/-- `R₃(38x + 9y = 9z) = 57039`. -/
theorem rado3_38_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 9 57039 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 9 (57039 - 1) c) := by
  have hN : N3 38 9 = 57039 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 9 (by norm_num) (by norm_num) rcnf_unsat_38_9,
    rado3_lower 38 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
