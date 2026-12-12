import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_17 : (rcnf 69 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_17.lrat") (by native_decide)

/-- `R₃(69x + 17y = 17z) = 335686`. -/
theorem rado3_69_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 17 335686 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 17 (335686 - 1) c) := by
  have hN : N3 69 17 = 335686 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 17 (by norm_num) (by norm_num) rcnf_unsat_69_17,
    rado3_lower 69 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
