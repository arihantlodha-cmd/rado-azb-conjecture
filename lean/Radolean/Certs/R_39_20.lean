import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_20 : (rcnf 39 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_20.lrat") (by native_decide)

/-- `R₃(39x + 20y = 20z) = 62440`. -/
theorem rado3_39_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 20 62440 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 20 (62440 - 1) c) := by
  have hN : N3 39 20 = 62440 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 20 (by norm_num) (by norm_num) rcnf_unsat_39_20,
    rado3_lower 39 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
