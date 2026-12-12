import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_5 : (rcnf 27 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_5.lrat") (by native_decide)

/-- `R₃(27x + 5y = 5z) = 20710`. -/
theorem rado3_27_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 5 20710 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 5 (20710 - 1) c) := by
  have hN : N3 27 5 = 20710 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 5 (by norm_num) (by norm_num) rcnf_unsat_27_5,
    rado3_lower 27 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
