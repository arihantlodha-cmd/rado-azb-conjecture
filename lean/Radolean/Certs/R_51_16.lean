import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_16 : (rcnf 51 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_16.lrat") (by native_decide)

/-- `R₃(51x + 16y = 16z) = 136936`. -/
theorem rado3_51_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 16 136936 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 16 (136936 - 1) c) := by
  have hN : N3 51 16 = 136936 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 16 (by norm_num) (by norm_num) rcnf_unsat_51_16,
    rado3_lower 51 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
