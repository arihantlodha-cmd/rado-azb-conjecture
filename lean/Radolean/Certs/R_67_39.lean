import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_39 : (rcnf 67 39).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_39.lrat") (by native_decide)

/-- `R₃(67x + 39y = 39z) = 310546`. -/
theorem rado3_67_39 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 39 310546 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 39 (310546 - 1) c) := by
  have hN : N3 67 39 = 310546 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 39 (by norm_num) (by norm_num) rcnf_unsat_67_39,
    rado3_lower 67 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
