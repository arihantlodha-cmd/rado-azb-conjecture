import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_15 : (rcnf 68 15).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_15.lrat") (by native_decide)

/-- `R₃(68x + 15y = 15z) = 321165`. -/
theorem rado3_68_15 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 15 321165 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 15 (321165 - 1) c) := by
  have hN : N3 68 15 = 321165 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 15 (by norm_num) (by norm_num) rcnf_unsat_68_15,
    rado3_lower 68 15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
