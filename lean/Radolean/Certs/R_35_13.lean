import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_35_13 : (rcnf 35 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_35_13.lrat") (by native_decide)

/-- `R₃(35x + 13y = 13z) = 45046`. -/
theorem rado3_35_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 35 13 45046 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 35 13 (45046 - 1) c) := by
  have hN : N3 35 13 = 45046 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 35 13 (by norm_num) (by norm_num) rcnf_unsat_35_13,
    rado3_lower 35 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
