import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_22 : (rcnf 67 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_22.lrat") (by native_decide)

/-- `R₃(67x + 22y = 22z) = 308268`. -/
theorem rado3_67_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 22 308268 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 22 (308268 - 1) c) := by
  have hN : N3 67 22 = 308268 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 22 (by norm_num) (by norm_num) rcnf_unsat_67_22,
    rado3_lower 67 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
