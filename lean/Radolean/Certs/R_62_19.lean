import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_62_19 : (rcnf 62 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_62_19.lrat") (by native_decide)

/-- `R₃(62x + 19y = 19z) = 244591`. -/
theorem rado3_62_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 62 19 244591 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 62 19 (244591 - 1) c) := by
  have hN : N3 62 19 = 244591 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 62 19 (by norm_num) (by norm_num) rcnf_unsat_62_19,
    rado3_lower 62 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
