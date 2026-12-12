import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_23 : (rcnf 49 23).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_23.lrat") (by native_decide)

/-- `R₃(49x + 23y = 23z) = 122354`. -/
theorem rado3_49_23 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 23 122354 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 23 (122354 - 1) c) := by
  have hN : N3 49 23 = 122354 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 23 (by norm_num) (by norm_num) rcnf_unsat_49_23,
    rado3_lower 49 23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
