import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_4 : (rcnf 19 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_4.lrat") (by native_decide)

/-- `R₃(19x + 4y = 4z) = 7392`. -/
theorem rado3_19_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 4 7392 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 4 (7392 - 1) c) := by
  have hN : N3 19 4 = 7392 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 4 (by norm_num) (by norm_num) rcnf_unsat_19_4,
    rado3_lower 19 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
