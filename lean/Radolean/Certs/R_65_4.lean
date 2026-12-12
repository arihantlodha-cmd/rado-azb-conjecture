import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_4 : (rcnf 65 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_4.lrat") (by native_decide)

/-- `R₃(65x + 4y = 4z) = 279436`. -/
theorem rado3_65_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 4 279436 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 4 (279436 - 1) c) := by
  have hN : N3 65 4 = 279436 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 4 (by norm_num) (by norm_num) rcnf_unsat_65_4,
    rado3_lower 65 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
