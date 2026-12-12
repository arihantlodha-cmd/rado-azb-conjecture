import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_3 : (rcnf 62 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_3.lrat") (by native_decide)

/-- `R₃(62x + 3y = 3z) = 242607`. -/
theorem rado3_62_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 3 242607 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 3 (242607 - 1) c) := by
  have hN : N3 62 3 = 242607 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 3 (by norm_num) (by norm_num) rcnf_unsat_62_3,
    rado3_lower 62 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
