import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_30 : (rcnf 61 30).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_30.lrat") (by native_decide)

/-- `R₃(61x + 30y = 30z) = 234424`. -/
theorem rado3_61_30 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 30 234424 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 30 (234424 - 1) c) := by
  have hN : N3 61 30 = 234424 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 30 (by norm_num) (by norm_num) rcnf_unsat_61_30,
    rado3_lower 61 30 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
