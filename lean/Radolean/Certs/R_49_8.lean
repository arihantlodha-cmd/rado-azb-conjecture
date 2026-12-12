import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_8 : (rcnf 49 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_8.lrat") (by native_decide)

/-- `R₃(49x + 8y = 8z) = 120884`. -/
theorem rado3_49_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 8 120884 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 8 (120884 - 1) c) := by
  have hN : N3 49 8 = 120884 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 8 (by norm_num) (by norm_num) rcnf_unsat_49_8,
    rado3_lower 49 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
