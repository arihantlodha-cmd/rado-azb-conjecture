import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_41 : (rcnf 70 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_41.lrat") (by native_decide)

/-- `R₃(70x + 41y = 41z) = 353711`. -/
theorem rado3_70_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 41 353711 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 41 (353711 - 1) c) := by
  have hN : N3 70 41 = 353711 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 41 (by norm_num) (by norm_num) rcnf_unsat_70_41,
    rado3_lower 70 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
