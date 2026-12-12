import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_20 : (rcnf 49 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_20.lrat") (by native_decide)

/-- `R₃(49x + 20y = 20z) = 122060`. -/
theorem rado3_49_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 20 122060 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 20 (122060 - 1) c) := by
  have hN : N3 49 20 = 122060 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 20 (by norm_num) (by norm_num) rcnf_unsat_49_20,
    rado3_lower 49 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
