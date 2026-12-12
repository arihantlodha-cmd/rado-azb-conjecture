import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_17 : (rcnf 44 17).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_17.lrat") (by native_decide)

/-- `R₃(44x + 17y = 17z) = 88661`. -/
theorem rado3_44_17 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 17 88661 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 17 (88661 - 1) c) := by
  have hN : N3 44 17 = 88661 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 17 (by norm_num) (by norm_num) rcnf_unsat_44_17,
    rado3_lower 44 17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
