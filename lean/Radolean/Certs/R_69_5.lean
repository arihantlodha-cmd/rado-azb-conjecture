import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_5 : (rcnf 69 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_5.lrat") (by native_decide)

/-- `R₃(69x + 5y = 5z) = 334030`. -/
theorem rado3_69_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 5 334030 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 5 (334030 - 1) c) := by
  have hN : N3 69 5 = 334030 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 5 (by norm_num) (by norm_num) rcnf_unsat_69_5,
    rado3_lower 69 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
