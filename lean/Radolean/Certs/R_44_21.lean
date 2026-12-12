import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_21 : (rcnf 44 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_21.lrat") (by native_decide)

/-- `R₃(44x + 21y = 21z) = 89013`. -/
theorem rado3_44_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 21 89013 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 21 (89013 - 1) c) := by
  have hN : N3 44 21 = 89013 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 21 (by norm_num) (by norm_num) rcnf_unsat_44_21,
    rado3_lower 44 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
