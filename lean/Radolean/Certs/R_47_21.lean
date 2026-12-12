import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_21 : (rcnf 47 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_21.lrat") (by native_decide)

/-- `R₃(47x + 21y = 21z) = 108054`. -/
theorem rado3_47_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 21 108054 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 21 (108054 - 1) c) := by
  have hN : N3 47 21 = 108054 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 21 (by norm_num) (by norm_num) rcnf_unsat_47_21,
    rado3_lower 47 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
