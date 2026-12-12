import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_13 : (rcnf 69 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_13.lrat") (by native_decide)

/-- `R₃(69x + 13y = 13z) = 335134`. -/
theorem rado3_69_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 13 335134 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 13 (335134 - 1) c) := by
  have hN : N3 69 13 = 335134 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 13 (by norm_num) (by norm_num) rcnf_unsat_69_13,
    rado3_lower 69 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
