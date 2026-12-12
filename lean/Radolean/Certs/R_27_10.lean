import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_10 : (rcnf 27 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_10.lrat") (by native_decide)

/-- `R₃(27x + 10y = 10z) = 20980`. -/
theorem rado3_27_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 10 20980 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 10 (20980 - 1) c) := by
  have hN : N3 27 10 = 20980 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 10 (by norm_num) (by norm_num) rcnf_unsat_27_10,
    rado3_lower 27 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
