import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_37 : (rcnf 68 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_37.lrat") (by native_decide)

/-- `R₃(68x + 37y = 37z) = 324157`. -/
theorem rado3_68_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 37 324157 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 37 (324157 - 1) c) := by
  have hN : N3 68 37 = 324157 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 37 (by norm_num) (by norm_num) rcnf_unsat_68_37,
    rado3_lower 68 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
