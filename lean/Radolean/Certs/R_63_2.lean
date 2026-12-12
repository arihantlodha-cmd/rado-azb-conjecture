import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_2 : (rcnf 63 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_2.lrat") (by native_decide)

/-- `R₃(63x + 2y = 2z) = 254332`. -/
theorem rado3_63_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 2 254332 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 2 (254332 - 1) c) := by
  have hN : N3 63 2 = 254332 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 2 (by norm_num) (by norm_num) rcnf_unsat_63_2,
    rado3_lower 63 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
