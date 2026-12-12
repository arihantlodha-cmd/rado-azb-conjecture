import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_41 : (rcnf 69 41).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_41.lrat") (by native_decide)

/-- `R₃(69x + 41y = 41z) = 338998`. -/
theorem rado3_69_41 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 41 338998 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 41 (338998 - 1) c) := by
  have hN : N3 69 41 = 338998 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 41 (by norm_num) (by norm_num) rcnf_unsat_69_41,
    rado3_lower 69 41 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
