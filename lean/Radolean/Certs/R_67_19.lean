import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_19 : (rcnf 67 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_19.lrat") (by native_decide)

/-- `R₃(67x + 19y = 19z) = 307866`. -/
theorem rado3_67_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 19 307866 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 19 (307866 - 1) c) := by
  have hN : N3 67 19 = 307866 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 19 (by norm_num) (by norm_num) rcnf_unsat_67_19,
    rado3_lower 67 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
