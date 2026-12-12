import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_27 : (rcnf 67 27).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_27.lrat") (by native_decide)

/-- `R₃(67x + 27y = 27z) = 308938`. -/
theorem rado3_67_27 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 27 308938 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 27 (308938 - 1) c) := by
  have hN : N3 67 27 = 308938 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 27 (by norm_num) (by norm_num) rcnf_unsat_67_27,
    rado3_lower 67 27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
