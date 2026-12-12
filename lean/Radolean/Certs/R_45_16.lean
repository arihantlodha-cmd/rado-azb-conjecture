import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_16 : (rcnf 45 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_16.lrat") (by native_decide)

/-- `R₃(45x + 16y = 16z) = 94636`. -/
theorem rado3_45_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 16 94636 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 16 (94636 - 1) c) := by
  have hN : N3 45 16 = 94636 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 16 (by norm_num) (by norm_num) rcnf_unsat_45_16,
    rado3_lower 45 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
