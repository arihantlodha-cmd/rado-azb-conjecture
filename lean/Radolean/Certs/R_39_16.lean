import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_16 : (rcnf 39 16).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_16.lrat") (by native_decide)

/-- `R₃(39x + 16y = 16z) = 62128`. -/
theorem rado3_39_16 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 16 62128 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 16 (62128 - 1) c) := by
  have hN : N3 39 16 = 62128 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 16 (by norm_num) (by norm_num) rcnf_unsat_39_16,
    rado3_lower 39 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
