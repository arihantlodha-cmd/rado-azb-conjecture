import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_27 : (rcnf 68 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_27.lrat") (by native_decide)

/-- `R₃(68x + 27y = 27z) = 322797`. -/
theorem rado3_68_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 27 322797 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 27 (322797 - 1) c) := by
  have hN : N3 68 27 = 322797 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 27 (by norm_num) (by norm_num) rcnf_unsat_68_27,
    rado3_lower 68 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
