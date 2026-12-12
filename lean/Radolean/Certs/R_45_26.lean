import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_26 : (rcnf 45 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_26.lrat") (by native_decide)

/-- `R₃(45x + 26y = 26z) = 95536`. -/
theorem rado3_45_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 26 95536 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 26 (95536 - 1) c) := by
  have hN : N3 45 26 = 95536 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 26 (by norm_num) (by norm_num) rcnf_unsat_45_26,
    rado3_lower 45 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
