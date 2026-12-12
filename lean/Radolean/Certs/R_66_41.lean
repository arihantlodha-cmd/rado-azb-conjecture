import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_66_41 : (rcnf 66 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_66_41.lrat") (by native_decide)

/-- `R₃(66x + 41y = 41z) = 297331`. -/
theorem rado3_66_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 66 41 297331 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 66 41 (297331 - 1) c) := by
  have hN : N3 66 41 = 297331 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 66 41 (by norm_num) (by norm_num) rcnf_unsat_66_41,
    rado3_lower 66 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
