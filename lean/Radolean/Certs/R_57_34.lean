import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_34 : (rcnf 57 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_34.lrat") (by native_decide)

/-- `R₃(57x + 34y = 34z) = 192376`. -/
theorem rado3_57_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 34 192376 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 34 (192376 - 1) c) := by
  have hN : N3 57 34 = 192376 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 34 (by norm_num) (by norm_num) rcnf_unsat_57_34,
    rado3_lower 57 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
