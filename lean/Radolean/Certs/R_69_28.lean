import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_28 : (rcnf 69 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_28.lrat") (by native_decide)

/-- `R₃(69x + 28y = 28z) = 337204`. -/
theorem rado3_69_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 28 337204 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 28 (337204 - 1) c) := by
  have hN : N3 69 28 = 337204 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 28 (by norm_num) (by norm_num) rcnf_unsat_69_28,
    rado3_lower 69 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
