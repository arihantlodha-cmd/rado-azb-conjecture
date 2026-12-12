import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_19_6 : (rcnf 19 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_19_6.lrat") (by native_decide)

/-- `R₃(19x + 6y = 6z) = 7468`. -/
theorem rado3_19_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 19 6 7468 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 19 6 (7468 - 1) c) := by
  have hN : N3 19 6 = 7468 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 19 6 (by norm_num) (by norm_num) rcnf_unsat_19_6,
    rado3_lower 19 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
