import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_25 : (rcnf 69 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_25.lrat") (by native_decide)

/-- `R₃(69x + 25y = 25z) = 336790`. -/
theorem rado3_69_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 25 336790 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 25 (336790 - 1) c) := by
  have hN : N3 69 25 = 336790 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 25 (by norm_num) (by norm_num) rcnf_unsat_69_25,
    rado3_lower 69 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
