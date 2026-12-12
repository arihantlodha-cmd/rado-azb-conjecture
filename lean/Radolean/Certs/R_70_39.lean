import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_70_39 : (rcnf 70 39).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_70_39.lrat") (by native_decide)

/-- `R₃(70x + 39y = 39z) = 353431`. -/
theorem rado3_70_39 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 70 39 353431 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 70 39 (353431 - 1) c) := by
  have hN : N3 70 39 = 353431 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 70 39 (by norm_num) (by norm_num) rcnf_unsat_70_39,
    rado3_lower 70 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
