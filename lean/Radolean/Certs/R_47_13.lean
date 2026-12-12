import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_13 : (rcnf 47 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_13.lrat") (by native_decide)

/-- `R₃(47x + 13y = 13z) = 107302`. -/
theorem rado3_47_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 13 107302 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 13 (107302 - 1) c) := by
  have hN : N3 47 13 = 107302 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 13 (by norm_num) (by norm_num) rcnf_unsat_47_13,
    rado3_lower 47 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
