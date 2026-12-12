import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_6 : (rcnf 61 6).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_6.lrat") (by native_decide)

/-- `R₃(61x + 6y = 6z) = 231496`. -/
theorem rado3_61_6 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 6 231496 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 6 (231496 - 1) c) := by
  have hN : N3 61 6 = 231496 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 6 (by norm_num) (by norm_num) rcnf_unsat_61_6,
    rado3_lower 61 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
