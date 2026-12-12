import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_50_31 : (rcnf 50 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_50_31.lrat") (by native_decide)

/-- `R₃(50x + 31y = 31z) = 130651`. -/
theorem rado3_50_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 50 31 130651 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 50 31 (130651 - 1) c) := by
  have hN : N3 50 31 = 130651 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 50 31 (by norm_num) (by norm_num) rcnf_unsat_50_31,
    rado3_lower 50 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
