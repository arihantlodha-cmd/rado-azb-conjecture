import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_15 : (rcnf 49 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_15.lrat") (by native_decide)

/-- `R₃(49x + 15y = 15z) = 121570`. -/
theorem rado3_49_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 15 121570 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 15 (121570 - 1) c) := by
  have hN : N3 49 15 = 121570 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 15 (by norm_num) (by norm_num) rcnf_unsat_49_15,
    rado3_lower 49 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
