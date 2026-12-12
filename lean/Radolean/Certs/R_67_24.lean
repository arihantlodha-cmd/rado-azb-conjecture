import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_24 : (rcnf 67 24).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_24.lrat") (by native_decide)

/-- `R₃(67x + 24y = 24z) = 308536`. -/
theorem rado3_67_24 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 24 308536 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 24 (308536 - 1) c) := by
  have hN : N3 67 24 = 308536 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 24 (by norm_num) (by norm_num) rcnf_unsat_67_24,
    rado3_lower 67 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
