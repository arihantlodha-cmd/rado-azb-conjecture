import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_5 : (rcnf 61 5).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_5.lrat") (by native_decide)

/-- `R₃(61x + 5y = 5z) = 231374`. -/
theorem rado3_61_5 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 5 231374 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 5 (231374 - 1) c) := by
  have hN : N3 61 5 = 231374 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 5 (by norm_num) (by norm_num) rcnf_unsat_61_5,
    rado3_lower 61 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
