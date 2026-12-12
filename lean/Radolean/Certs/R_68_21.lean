import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_21 : (rcnf 68 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_21.lrat") (by native_decide)

/-- `R₃(68x + 21y = 21z) = 321981`. -/
theorem rado3_68_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 21 321981 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 21 (321981 - 1) c) := by
  have hN : N3 68 21 = 321981 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 21 (by norm_num) (by norm_num) rcnf_unsat_68_21,
    rado3_lower 68 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
