import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_19 : (rcnf 68 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_19.lrat") (by native_decide)

/-- `R₃(68x + 19y = 19z) = 321709`. -/
theorem rado3_68_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 19 321709 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 19 (321709 - 1) c) := by
  have hN : N3 68 19 = 321709 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 19 (by norm_num) (by norm_num) rcnf_unsat_68_19,
    rado3_lower 68 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
