import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_72_31 : (rcnf 72 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_72_31.lrat") (by native_decide)

/-- `R₃(72x + 31y = 31z) = 382969`. -/
theorem rado3_72_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 72 31 382969 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 72 31 (382969 - 1) c) := by
  have hN : N3 72 31 = 382969 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 72 31 (by norm_num) (by norm_num) rcnf_unsat_72_31,
    rado3_lower 72 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
