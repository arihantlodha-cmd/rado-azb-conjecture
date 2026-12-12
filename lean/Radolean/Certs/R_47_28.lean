import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_28 : (rcnf 47 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_28.lrat") (by native_decide)

/-- `R₃(47x + 28y = 28z) = 108712`. -/
theorem rado3_47_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 28 108712 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 28 (108712 - 1) c) := by
  have hN : N3 47 28 = 108712 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 28 (by norm_num) (by norm_num) rcnf_unsat_47_28,
    rado3_lower 47 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
