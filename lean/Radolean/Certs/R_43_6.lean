import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_43_6 : (rcnf 43 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_43_6.lrat") (by native_decide)

/-- `R₃(43x + 6y = 6z) = 81916`. -/
theorem rado3_43_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 43 6 81916 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 43 6 (81916 - 1) c) := by
  have hN : N3 43 6 = 81916 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 43 6 (by norm_num) (by norm_num) rcnf_unsat_43_6,
    rado3_lower 43 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
