import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_59_37 : (rcnf 59 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_59_37.lrat") (by native_decide)

/-- `R₃(59x + 37y = 37z) = 213286`. -/
theorem rado3_59_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 59 37 213286 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 59 37 (213286 - 1) c) := by
  have hN : N3 59 37 = 213286 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 59 37 (by norm_num) (by norm_num) rcnf_unsat_59_37,
    rado3_lower 59 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
