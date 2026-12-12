import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_35 : (rcnf 62 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_35.lrat") (by native_decide)

/-- `R₃(62x + 35y = 35z) = 246575`. -/
theorem rado3_62_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 35 246575 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 35 (246575 - 1) c) := by
  have hN : N3 62 35 = 246575 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 35 (by norm_num) (by norm_num) rcnf_unsat_62_35,
    rado3_lower 62 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
