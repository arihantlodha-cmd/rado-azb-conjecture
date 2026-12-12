import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_18 : (rcnf 59 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_18.lrat") (by native_decide)

/-- `R₃(59x + 18y = 18z) = 211044`. -/
theorem rado3_59_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 18 211044 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 18 (211044 - 1) c) := by
  have hN : N3 59 18 = 211044 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 18 (by norm_num) (by norm_num) rcnf_unsat_59_18,
    rado3_lower 59 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
