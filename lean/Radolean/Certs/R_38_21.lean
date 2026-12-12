import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_38_21 : (rcnf 38 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_38_21.lrat") (by native_decide)

/-- `R₃(38x + 21y = 21z) = 57951`. -/
theorem rado3_38_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 38 21 57951 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 38 21 (57951 - 1) c) := by
  have hN : N3 38 21 = 57951 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 38 21 (by norm_num) (by norm_num) rcnf_unsat_38_21,
    rado3_lower 38 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
