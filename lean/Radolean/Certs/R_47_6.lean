import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_6 : (rcnf 47 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_6.lrat") (by native_decide)

/-- `R₃(47x + 6y = 6z) = 106644`. -/
theorem rado3_47_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 6 106644 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 6 (106644 - 1) c) := by
  have hN : N3 47 6 = 106644 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 6 (by norm_num) (by norm_num) rcnf_unsat_47_6,
    rado3_lower 47 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
