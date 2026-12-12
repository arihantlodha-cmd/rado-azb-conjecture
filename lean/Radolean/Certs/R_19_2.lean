import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_2 : (rcnf 19 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_2.lrat") (by native_decide)

/-- `R₃(19x + 2y = 2z) = 7316`. -/
theorem rado3_19_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 2 7316 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 2 (7316 - 1) c) := by
  have hN : N3 19 2 = 7316 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 2 (by norm_num) (by norm_num) rcnf_unsat_19_2,
    rado3_lower 19 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
