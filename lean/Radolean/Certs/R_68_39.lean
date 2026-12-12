import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_39 : (rcnf 68 39).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_39.lrat") (by native_decide)

/-- `R₃(68x + 39y = 39z) = 324429`. -/
theorem rado3_68_39 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 39 324429 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 39 (324429 - 1) c) := by
  have hN : N3 68 39 = 324429 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 39 (by norm_num) (by norm_num) rcnf_unsat_68_39,
    rado3_lower 68 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
