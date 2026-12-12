import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_18 : (rcnf 49 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_18.lrat") (by native_decide)

/-- `R₃(49x + 18y = 18z) = 121864`. -/
theorem rado3_49_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 18 121864 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 18 (121864 - 1) c) := by
  have hN : N3 49 18 = 121864 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 18 (by norm_num) (by norm_num) rcnf_unsat_49_18,
    rado3_lower 49 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
