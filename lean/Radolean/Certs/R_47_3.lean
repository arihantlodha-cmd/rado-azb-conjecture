import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_3 : (rcnf 47 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_3.lrat") (by native_decide)

/-- `R₃(47x + 3y = 3z) = 106362`. -/
theorem rado3_47_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 3 106362 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 3 (106362 - 1) c) := by
  have hN : N3 47 3 = 106362 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 3 (by norm_num) (by norm_num) rcnf_unsat_47_3,
    rado3_lower 47 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
