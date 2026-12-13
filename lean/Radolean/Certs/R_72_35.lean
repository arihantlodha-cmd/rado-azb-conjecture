import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_35 : (rcnf 72 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_35.lrat") (by native_decide)

/-- `R₃(72x + 35y = 35z) = 383545`. -/
theorem rado3_72_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 35 383545 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 35 (383545 - 1) c) := by
  have hN : N3 72 35 = 383545 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 35 (by norm_num) (by norm_num) rcnf_unsat_72_35,
    rado3_lower 72 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
