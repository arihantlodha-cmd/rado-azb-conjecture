import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_20 : (rcnf 61 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_20.lrat") (by native_decide)

/-- `R₃(61x + 20y = 20z) = 233204`. -/
theorem rado3_61_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 20 233204 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 20 (233204 - 1) c) := by
  have hN : N3 61 20 = 233204 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 20 (by norm_num) (by norm_num) rcnf_unsat_61_20,
    rado3_lower 61 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
