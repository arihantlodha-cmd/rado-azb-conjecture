import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_5 : (rcnf 63 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_5.lrat") (by native_decide)

/-- `R₃(63x + 5y = 5z) = 254710`. -/
theorem rado3_63_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 5 254710 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 5 (254710 - 1) c) := by
  have hN : N3 63 5 = 254710 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 5 (by norm_num) (by norm_num) rcnf_unsat_63_5,
    rado3_lower 63 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
