import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_4 : (rcnf 67 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_4.lrat") (by native_decide)

/-- `R₃(67x + 4y = 4z) = 305856`. -/
theorem rado3_67_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 4 305856 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 4 (305856 - 1) c) := by
  have hN : N3 67 4 = 305856 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 4 (by norm_num) (by norm_num) rcnf_unsat_67_4,
    rado3_lower 67 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
