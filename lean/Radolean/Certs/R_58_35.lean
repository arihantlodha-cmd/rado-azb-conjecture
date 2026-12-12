import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_35 : (rcnf 58 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_35.lrat") (by native_decide)

/-- `R₃(58x + 35y = 35z) = 202595`. -/
theorem rado3_58_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 35 202595 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 35 (202595 - 1) c) := by
  have hN : N3 58 35 = 202595 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 35 (by norm_num) (by norm_num) rcnf_unsat_58_35,
    rado3_lower 58 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
