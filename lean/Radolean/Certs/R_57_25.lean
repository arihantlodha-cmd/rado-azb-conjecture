import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_25 : (rcnf 57 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_25.lrat") (by native_decide)

/-- `R₃(57x + 25y = 25z) = 191350`. -/
theorem rado3_57_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 25 191350 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 25 (191350 - 1) c) := by
  have hN : N3 57 25 = 191350 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 25 (by norm_num) (by norm_num) rcnf_unsat_57_25,
    rado3_lower 57 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
