import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_38 : (rcnf 63 38).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_38.lrat") (by native_decide)

/-- `R₃(63x + 38y = 38z) = 258868`. -/
theorem rado3_63_38 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 38 258868 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 38 (258868 - 1) c) := by
  have hN : N3 63 38 = 258868 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 38 (by norm_num) (by norm_num) rcnf_unsat_63_38,
    rado3_lower 63 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
