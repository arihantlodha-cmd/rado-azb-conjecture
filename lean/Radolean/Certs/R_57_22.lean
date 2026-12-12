import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_22 : (rcnf 57 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_22.lrat") (by native_decide)

/-- `R₃(57x + 22y = 22z) = 191008`. -/
theorem rado3_57_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 22 191008 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 22 (191008 - 1) c) := by
  have hN : N3 57 22 = 191008 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 22 (by norm_num) (by norm_num) rcnf_unsat_57_22,
    rado3_lower 57 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
