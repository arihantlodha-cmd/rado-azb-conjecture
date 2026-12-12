import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_4 : (rcnf 33 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_4.lrat") (by native_decide)

/-- `R₃(33x + 4y = 4z) = 37324`. -/
theorem rado3_33_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 4 37324 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 4 (37324 - 1) c) := by
  have hN : N3 33 4 = 37324 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 4 (by norm_num) (by norm_num) rcnf_unsat_33_4,
    rado3_lower 33 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
