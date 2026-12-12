import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_34 : (rcnf 69 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_34.lrat") (by native_decide)

/-- `R₃(69x + 34y = 34z) = 338032`. -/
theorem rado3_69_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 34 338032 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 34 (338032 - 1) c) := by
  have hN : N3 69 34 = 338032 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 34 (by norm_num) (by norm_num) rcnf_unsat_69_34,
    rado3_lower 69 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
