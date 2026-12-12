import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_10 : (rcnf 63 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_10.lrat") (by native_decide)

/-- `R₃(63x + 10y = 10z) = 255340`. -/
theorem rado3_63_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 10 255340 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 10 (255340 - 1) c) := by
  have hN : N3 63 10 = 255340 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 10 (by norm_num) (by norm_num) rcnf_unsat_63_10,
    rado3_lower 63 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
