import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_10 : (rcnf 31 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_10.lrat") (by native_decide)

/-- `R₃(31x + 10y = 10z) = 31404`. -/
theorem rado3_31_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 10 31404 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 10 (31404 - 1) c) := by
  have hN : N3 31 10 = 31404 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 10 (by norm_num) (by norm_num) rcnf_unsat_31_10,
    rado3_lower 31 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
