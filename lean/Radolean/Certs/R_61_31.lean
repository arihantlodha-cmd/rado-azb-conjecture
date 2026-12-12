import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_31 : (rcnf 61 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_31.lrat") (by native_decide)

/-- `R₃(61x + 31y = 31z) = 234546`. -/
theorem rado3_61_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 31 234546 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 31 (234546 - 1) c) := by
  have hN : N3 61 31 = 234546 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 31 (by norm_num) (by norm_num) rcnf_unsat_61_31,
    rado3_lower 61 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
