import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_21 : (rcnf 67 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_21.lrat") (by native_decide)

/-- `R₃(67x + 21y = 21z) = 308134`. -/
theorem rado3_67_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 21 308134 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 21 (308134 - 1) c) := by
  have hN : N3 67 21 = 308134 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 21 (by norm_num) (by norm_num) rcnf_unsat_67_21,
    rado3_lower 67 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
