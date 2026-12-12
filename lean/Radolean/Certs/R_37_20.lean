import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_20 : (rcnf 37 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_20.lrat") (by native_decide)

/-- `R₃(37x + 20y = 20z) = 53540`. -/
theorem rado3_37_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 20 53540 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 20 (53540 - 1) c) := by
  have hN : N3 37 20 = 53540 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 20 (by norm_num) (by norm_num) rcnf_unsat_37_20,
    rado3_lower 37 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
