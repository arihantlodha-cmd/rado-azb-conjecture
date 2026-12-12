import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_20 : (rcnf 71 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_20.lrat") (by native_decide)

/-- `R₃(71x + 20y = 20z) = 365864`. -/
theorem rado3_71_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 20 365864 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 20 (365864 - 1) c) := by
  have hN : N3 71 20 = 365864 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 20 (by norm_num) (by norm_num) rcnf_unsat_71_20,
    rado3_lower 71 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
