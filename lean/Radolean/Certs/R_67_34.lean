import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_34 : (rcnf 67 34).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_34.lrat") (by native_decide)

/-- `R₃(67x + 34y = 34z) = 309876`. -/
theorem rado3_67_34 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 34 309876 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 34 (309876 - 1) c) := by
  have hN : N3 67 34 = 309876 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 34 (by norm_num) (by norm_num) rcnf_unsat_67_34,
    rado3_lower 67 34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
