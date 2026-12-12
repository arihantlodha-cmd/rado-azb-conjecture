import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_68_11 : (rcnf 68 11).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_68_11.lrat") (by native_decide)

/-- `R₃(68x + 11y = 11z) = 320621`. -/
theorem rado3_68_11 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 68 11 320621 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 68 11 (320621 - 1) c) := by
  have hN : N3 68 11 = 320621 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 68 11 (by norm_num) (by norm_num) rcnf_unsat_68_11,
    rado3_lower 68 11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
