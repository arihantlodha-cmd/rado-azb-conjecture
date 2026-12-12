import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_37_7 : (rcnf 37 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_37_7.lrat") (by native_decide)

/-- `R₃(37x + 7y = 7z) = 52578`. -/
theorem rado3_37_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 37 7 52578 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 37 7 (52578 - 1) c) := by
  have hN : N3 37 7 = 52578 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 37 7 (by norm_num) (by norm_num) rcnf_unsat_37_7,
    rado3_lower 37 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
