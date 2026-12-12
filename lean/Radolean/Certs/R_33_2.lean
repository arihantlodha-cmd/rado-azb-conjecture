import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_33_2 : (rcnf 33 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_33_2.lrat") (by native_decide)

/-- `R₃(33x + 2y = 2z) = 37192`. -/
theorem rado3_33_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 33 2 37192 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 33 2 (37192 - 1) c) := by
  have hN : N3 33 2 = 37192 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 33 2 (by norm_num) (by norm_num) rcnf_unsat_33_2,
    rado3_lower 33 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
