import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_29 : (rcnf 57 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_29.lrat") (by native_decide)

/-- `R₃(57x + 29y = 29z) = 191806`. -/
theorem rado3_57_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 29 191806 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 29 (191806 - 1) c) := by
  have hN : N3 57 29 = 191806 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 29 (by norm_num) (by norm_num) rcnf_unsat_57_29,
    rado3_lower 57 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
