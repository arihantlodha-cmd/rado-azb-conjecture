import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_11 : (rcnf 67 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_11.lrat") (by native_decide)

/-- `R₃(67x + 11y = 11z) = 306794`. -/
theorem rado3_67_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 11 306794 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 11 (306794 - 1) c) := by
  have hN : N3 67 11 = 306794 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 11 (by norm_num) (by norm_num) rcnf_unsat_67_11,
    rado3_lower 67 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
