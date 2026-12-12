import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_12 : (rcnf 47 12).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_12.lrat") (by native_decide)

/-- `R₃(47x + 12y = 12z) = 107208`. -/
theorem rado3_47_12 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 12 107208 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 12 (107208 - 1) c) := by
  have hN : N3 47 12 = 107208 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 12 (by norm_num) (by norm_num) rcnf_unsat_47_12,
    rado3_lower 47 12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
