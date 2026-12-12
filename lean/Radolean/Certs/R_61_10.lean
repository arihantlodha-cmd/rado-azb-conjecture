import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_10 : (rcnf 61 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_10.lrat") (by native_decide)

/-- `R₃(61x + 10y = 10z) = 231984`. -/
theorem rado3_61_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 10 231984 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 10 (231984 - 1) c) := by
  have hN : N3 61 10 = 231984 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 10 (by norm_num) (by norm_num) rcnf_unsat_61_10,
    rado3_lower 61 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
