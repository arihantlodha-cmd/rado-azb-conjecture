import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_10 : (rcnf 37 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_10.lrat") (by native_decide)

/-- `R₃(37x + 10y = 10z) = 52800`. -/
theorem rado3_37_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 10 52800 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 10 (52800 - 1) c) := by
  have hN : N3 37 10 = 52800 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 10 (by norm_num) (by norm_num) rcnf_unsat_37_10,
    rado3_lower 37 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
