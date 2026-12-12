import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_35 : (rcnf 61 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_35.lrat") (by native_decide)

/-- `R₃(61x + 35y = 35z) = 235034`. -/
theorem rado3_61_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 35 235034 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 35 (235034 - 1) c) := by
  have hN : N3 61 35 = 235034 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 35 (by norm_num) (by norm_num) rcnf_unsat_61_35,
    rado3_lower 61 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
