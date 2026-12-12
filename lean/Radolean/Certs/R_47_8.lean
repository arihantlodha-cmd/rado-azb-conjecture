import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_8 : (rcnf 47 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_8.lrat") (by native_decide)

/-- `R₃(47x + 8y = 8z) = 106832`. -/
theorem rado3_47_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 8 106832 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 8 (106832 - 1) c) := by
  have hN : N3 47 8 = 106832 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 8 (by norm_num) (by norm_num) rcnf_unsat_47_8,
    rado3_lower 47 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
