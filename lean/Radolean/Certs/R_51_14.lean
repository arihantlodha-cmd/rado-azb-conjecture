import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_51_14 : (rcnf 51 14).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_51_14.lrat") (by native_decide)

/-- `R₃(51x + 14y = 14z) = 136732`. -/
theorem rado3_51_14 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 51 14 136732 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 51 14 (136732 - 1) c) := by
  have hN : N3 51 14 = 136732 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 51 14 (by norm_num) (by norm_num) rcnf_unsat_51_14,
    rado3_lower 51 14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
