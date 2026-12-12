import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_19 : (rcnf 58 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_19.lrat") (by native_decide)

/-- `R₃(58x + 19y = 19z) = 200739`. -/
theorem rado3_58_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 19 200739 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 19 (200739 - 1) c) := by
  have hN : N3 58 19 = 200739 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 19 (by norm_num) (by norm_num) rcnf_unsat_58_19,
    rado3_lower 58 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
