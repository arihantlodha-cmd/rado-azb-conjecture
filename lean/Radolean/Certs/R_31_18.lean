import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_31_18 : (rcnf 31 18).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_31_18.lrat") (by native_decide)

/-- `R₃(31x + 18y = 18z) = 31900`. -/
theorem rado3_31_18 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 31 18 31900 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 31 18 (31900 - 1) c) := by
  have hN : N3 31 18 = 31900 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 31 18 (by norm_num) (by norm_num) rcnf_unsat_31_18,
    rado3_lower 31 18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
