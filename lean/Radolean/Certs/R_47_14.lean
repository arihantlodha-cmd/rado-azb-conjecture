import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_14 : (rcnf 47 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_14.lrat") (by native_decide)

/-- `R₃(47x + 14y = 14z) = 107396`. -/
theorem rado3_47_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 14 107396 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 14 (107396 - 1) c) := by
  have hN : N3 47 14 = 107396 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 14 (by norm_num) (by norm_num) rcnf_unsat_47_14,
    rado3_lower 47 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
