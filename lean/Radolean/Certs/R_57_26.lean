import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_26 : (rcnf 57 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_26.lrat") (by native_decide)

/-- `R₃(57x + 26y = 26z) = 191464`. -/
theorem rado3_57_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 26 191464 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 26 (191464 - 1) c) := by
  have hN : N3 57 26 = 191464 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 26 (by norm_num) (by norm_num) rcnf_unsat_57_26,
    rado3_lower 57 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
