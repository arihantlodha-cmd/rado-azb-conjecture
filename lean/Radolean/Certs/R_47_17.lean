import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_17 : (rcnf 47 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_17.lrat") (by native_decide)

/-- `R₃(47x + 17y = 17z) = 107678`. -/
theorem rado3_47_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 17 107678 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 17 (107678 - 1) c) := by
  have hN : N3 47 17 = 107678 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 17 (by norm_num) (by norm_num) rcnf_unsat_47_17,
    rado3_lower 47 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
