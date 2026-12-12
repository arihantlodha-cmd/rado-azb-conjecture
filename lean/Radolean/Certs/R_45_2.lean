import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_45_2 : (rcnf 45 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_45_2.lrat") (by native_decide)

/-- `R₃(45x + 2y = 2z) = 93376`. -/
theorem rado3_45_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 45 2 93376 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 45 2 (93376 - 1) c) := by
  have hN : N3 45 2 = 93376 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 45 2 (by norm_num) (by norm_num) rcnf_unsat_45_2,
    rado3_lower 45 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
