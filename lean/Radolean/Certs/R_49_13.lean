import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_49_13 : (rcnf 49 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_49_13.lrat") (by native_decide)

/-- `R₃(49x + 13y = 13z) = 121374`. -/
theorem rado3_49_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 49 13 121374 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 49 13 (121374 - 1) c) := by
  have hN : N3 49 13 = 121374 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 49 13 (by norm_num) (by norm_num) rcnf_unsat_49_13,
    rado3_lower 49 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
