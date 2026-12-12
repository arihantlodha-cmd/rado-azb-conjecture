import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_29 : (rcnf 64 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_29.lrat") (by native_decide)

/-- `R₃(64x + 29y = 29z) = 270017`. -/
theorem rado3_64_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 29 270017 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 29 (270017 - 1) c) := by
  have hN : N3 64 29 = 270017 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 29 (by norm_num) (by norm_num) rcnf_unsat_64_29,
    rado3_lower 64 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
