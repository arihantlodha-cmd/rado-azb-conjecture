import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_2 : (rcnf 61 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_2.lrat") (by native_decide)

/-- `R₃(61x + 2y = 2z) = 231008`. -/
theorem rado3_61_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 2 231008 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 2 (231008 - 1) c) := by
  have hN : N3 61 2 = 231008 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 2 (by norm_num) (by norm_num) rcnf_unsat_61_2,
    rado3_lower 61 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
