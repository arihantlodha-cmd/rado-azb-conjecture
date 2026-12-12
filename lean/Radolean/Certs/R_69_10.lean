import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_10 : (rcnf 69 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_10.lrat") (by native_decide)

/-- `R₃(69x + 10y = 10z) = 334720`. -/
theorem rado3_69_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 10 334720 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 10 (334720 - 1) c) := by
  have hN : N3 69 10 = 334720 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 10 (by norm_num) (by norm_num) rcnf_unsat_69_10,
    rado3_lower 69 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
