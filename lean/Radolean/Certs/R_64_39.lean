import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_39 : (rcnf 64 39).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_39.lrat") (by native_decide)

/-- `R₃(64x + 39y = 39z) = 271297`. -/
theorem rado3_64_39 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 39 271297 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 39 (271297 - 1) c) := by
  have hN : N3 64 39 = 271297 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 39 (by norm_num) (by norm_num) rcnf_unsat_64_39,
    rado3_lower 64 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
