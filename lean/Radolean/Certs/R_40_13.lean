import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_40_13 : (rcnf 40 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_40_13.lrat") (by native_decide)

/-- `R₃(40x + 13y = 13z) = 66681`. -/
theorem rado3_40_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 40 13 66681 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 40 13 (66681 - 1) c) := by
  have hN : N3 40 13 = 66681 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 40 13 (by norm_num) (by norm_num) rcnf_unsat_40_13,
    rado3_lower 40 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
