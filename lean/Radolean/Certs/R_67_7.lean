import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_7 : (rcnf 67 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_7.lrat") (by native_decide)

/-- `R₃(67x + 7y = 7z) = 306258`. -/
theorem rado3_67_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 7 306258 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 7 (306258 - 1) c) := by
  have hN : N3 67 7 = 306258 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 7 (by norm_num) (by norm_num) rcnf_unsat_67_7,
    rado3_lower 67 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
