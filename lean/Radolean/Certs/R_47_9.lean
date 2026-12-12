import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_9 : (rcnf 47 9).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_9.lrat") (by native_decide)

/-- `R₃(47x + 9y = 9z) = 106926`. -/
theorem rado3_47_9 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 9 106926 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 9 (106926 - 1) c) := by
  have hN : N3 47 9 = 106926 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 9 (by norm_num) (by norm_num) rcnf_unsat_47_9,
    rado3_lower 47 9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
