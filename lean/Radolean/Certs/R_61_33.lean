import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_33 : (rcnf 61 33).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_33.lrat") (by native_decide)

/-- `R₃(61x + 33y = 33z) = 234790`. -/
theorem rado3_61_33 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 33 234790 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 33 (234790 - 1) c) := by
  have hN : N3 61 33 = 234790 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 33 (by norm_num) (by norm_num) rcnf_unsat_61_33,
    rado3_lower 61 33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
