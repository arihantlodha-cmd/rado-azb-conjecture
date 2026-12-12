import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_4 : (rcnf 35 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_4.lrat") (by native_decide)

/-- `R₃(35x + 4y = 4z) = 44416`. -/
theorem rado3_35_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 4 44416 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 4 (44416 - 1) c) := by
  have hN : N3 35 4 = 44416 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 4 (by norm_num) (by norm_num) rcnf_unsat_35_4,
    rado3_lower 35 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
