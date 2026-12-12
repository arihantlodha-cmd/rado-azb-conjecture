import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_65_16 : (rcnf 65 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_65_16.lrat") (by native_decide)

/-- `R₃(65x + 16y = 16z) = 280996`. -/
theorem rado3_65_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 65 16 280996 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 65 16 (280996 - 1) c) := by
  have hN : N3 65 16 = 280996 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 65 16 (by norm_num) (by norm_num) rcnf_unsat_65_16,
    rado3_lower 65 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
