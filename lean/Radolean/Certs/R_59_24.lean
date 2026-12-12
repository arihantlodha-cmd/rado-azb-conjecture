import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_24 : (rcnf 59 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_24.lrat") (by native_decide)

/-- `R₃(59x + 24y = 24z) = 211752`. -/
theorem rado3_59_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 24 211752 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 24 (211752 - 1) c) := by
  have hN : N3 59 24 = 211752 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 24 (by norm_num) (by norm_num) rcnf_unsat_59_24,
    rado3_lower 59 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
