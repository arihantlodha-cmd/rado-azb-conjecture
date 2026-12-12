import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_25 : (rcnf 71 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_25.lrat") (by native_decide)

/-- `R₃(71x + 25y = 25z) = 366574`. -/
theorem rado3_71_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 25 366574 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 25 (366574 - 1) c) := by
  have hN : N3 71 25 = 366574 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 25 (by norm_num) (by norm_num) rcnf_unsat_71_25,
    rado3_lower 71 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
