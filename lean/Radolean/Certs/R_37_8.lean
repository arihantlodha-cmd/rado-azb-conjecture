import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_8 : (rcnf 37 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_8.lrat") (by native_decide)

/-- `R₃(37x + 8y = 8z) = 52652`. -/
theorem rado3_37_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 8 52652 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 8 (52652 - 1) c) := by
  have hN : N3 37 8 = 52652 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 8 (by norm_num) (by norm_num) rcnf_unsat_37_8,
    rado3_lower 37 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
