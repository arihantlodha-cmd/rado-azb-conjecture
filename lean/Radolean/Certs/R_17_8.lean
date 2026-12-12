import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_17_8 : (rcnf 17 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_17_8.lrat") (by native_decide)

/-- `R₃(17x + 8y = 8z) = 5492`. -/
theorem rado3_17_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 17 8 5492 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 17 8 (5492 - 1) c) := by
  have hN : N3 17 8 = 5492 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 17 8 (by norm_num) (by norm_num) rcnf_unsat_17_8,
    rado3_lower 17 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
