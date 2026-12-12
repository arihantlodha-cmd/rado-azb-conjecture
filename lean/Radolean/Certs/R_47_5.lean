import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_5 : (rcnf 47 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_5.lrat") (by native_decide)

/-- `R₃(47x + 5y = 5z) = 106550`. -/
theorem rado3_47_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 5 106550 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 5 (106550 - 1) c) := by
  have hN : N3 47 5 = 106550 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 5 (by norm_num) (by norm_num) rcnf_unsat_47_5,
    rado3_lower 47 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
