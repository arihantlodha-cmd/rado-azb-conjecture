import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_22 : (rcnf 47 22).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_22.lrat") (by native_decide)

/-- `R₃(47x + 22y = 22z) = 108148`. -/
theorem rado3_47_22 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 22 108148 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 22 (108148 - 1) c) := by
  have hN : N3 47 22 = 108148 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 22 (by norm_num) (by norm_num) rcnf_unsat_47_22,
    rado3_lower 47 22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
