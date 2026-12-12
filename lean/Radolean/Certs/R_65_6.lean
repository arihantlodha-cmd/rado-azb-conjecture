import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_6 : (rcnf 65 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_6.lrat") (by native_decide)

/-- `R₃(65x + 6y = 6z) = 279696`. -/
theorem rado3_65_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 6 279696 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 6 (279696 - 1) c) := by
  have hN : N3 65 6 = 279696 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 6 (by norm_num) (by norm_num) rcnf_unsat_65_6,
    rado3_lower 65 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
