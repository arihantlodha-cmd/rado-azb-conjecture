import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_8 : (rcnf 19 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_8.lrat") (by native_decide)

/-- `R₃(19x + 8y = 8z) = 7544`. -/
theorem rado3_19_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 8 7544 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 8 (7544 - 1) c) := by
  have hN : N3 19 8 = 7544 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 8 (by norm_num) (by norm_num) rcnf_unsat_19_8,
    rado3_lower 19 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
