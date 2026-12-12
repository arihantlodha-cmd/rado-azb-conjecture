import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_2 : (rcnf 65 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_2.lrat") (by native_decide)

/-- `R₃(65x + 2y = 2z) = 279176`. -/
theorem rado3_65_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 2 279176 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 2 (279176 - 1) c) := by
  have hN : N3 65 2 = 279176 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 2 (by norm_num) (by norm_num) rcnf_unsat_65_2,
    rado3_lower 65 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
