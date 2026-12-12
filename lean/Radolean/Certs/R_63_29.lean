import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_29 : (rcnf 63 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_29.lrat") (by native_decide)

/-- `R₃(63x + 29y = 29z) = 257734`. -/
theorem rado3_63_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 29 257734 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 29 (257734 - 1) c) := by
  have hN : N3 63 29 = 257734 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 29 (by norm_num) (by norm_num) rcnf_unsat_63_29,
    rado3_lower 63 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
