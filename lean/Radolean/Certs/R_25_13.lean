import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_25_13 : (rcnf 25 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_25_13.lrat") (by native_decide)

/-- `R₃(25x + 13y = 13z) = 16926`. -/
theorem rado3_25_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 25 13 16926 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 25 13 (16926 - 1) c) := by
  have hN : N3 25 13 = 16926 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 25 13 (by norm_num) (by norm_num) rcnf_unsat_25_13,
    rado3_lower 25 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
