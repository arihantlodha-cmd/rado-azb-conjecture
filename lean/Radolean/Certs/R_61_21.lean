import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_21 : (rcnf 61 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_21.lrat") (by native_decide)

/-- `R₃(61x + 21y = 21z) = 233326`. -/
theorem rado3_61_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 21 233326 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 21 (233326 - 1) c) := by
  have hN : N3 61 21 = 233326 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 21 (by norm_num) (by norm_num) rcnf_unsat_61_21,
    rado3_lower 61 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
