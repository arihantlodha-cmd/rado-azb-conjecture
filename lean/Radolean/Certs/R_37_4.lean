import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_4 : (rcnf 37 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_4.lrat") (by native_decide)

/-- `R₃(37x + 4y = 4z) = 52356`. -/
theorem rado3_37_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 4 52356 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 4 (52356 - 1) c) := by
  have hN : N3 37 4 = 52356 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 4 (by norm_num) (by norm_num) rcnf_unsat_37_4,
    rado3_lower 37 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
