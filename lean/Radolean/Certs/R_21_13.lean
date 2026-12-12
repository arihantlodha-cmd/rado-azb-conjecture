import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_13 : (rcnf 21 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_13.lrat") (by native_decide)

/-- `R₃(21x + 13y = 13z) = 10270`. -/
theorem rado3_21_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 13 10270 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 13 (10270 - 1) c) := by
  have hN : N3 21 13 = 10270 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 13 (by norm_num) (by norm_num) rcnf_unsat_21_13,
    rado3_lower 21 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
