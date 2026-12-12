import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_35 : (rcnf 67 35).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_35.lrat") (by native_decide)

/-- `R₃(67x + 35y = 35z) = 310010`. -/
theorem rado3_67_35 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 35 310010 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 35 (310010 - 1) c) := by
  have hN : N3 67 35 = 310010 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 35 (by norm_num) (by norm_num) rcnf_unsat_67_35,
    rado3_lower 67 35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
