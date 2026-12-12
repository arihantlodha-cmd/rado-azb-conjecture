import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_38 : (rcnf 61 38).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_38.lrat") (by native_decide)

/-- `R₃(61x + 38y = 38z) = 235400`. -/
theorem rado3_61_38 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 38 235400 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 38 (235400 - 1) c) := by
  have hN : N3 61 38 = 235400 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 38 (by norm_num) (by norm_num) rcnf_unsat_61_38,
    rado3_lower 61 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
