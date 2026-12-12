import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_34 : (rcnf 63 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_34.lrat") (by native_decide)

/-- `R₃(63x + 34y = 34z) = 258364`. -/
theorem rado3_63_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 34 258364 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 34 (258364 - 1) c) := by
  have hN : N3 63 34 = 258364 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 34 (by norm_num) (by norm_num) rcnf_unsat_63_34,
    rado3_lower 63 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
