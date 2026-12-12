import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_25 : (rcnf 47 25).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_25.lrat") (by native_decide)

/-- `R₃(47x + 25y = 25z) = 108430`. -/
theorem rado3_47_25 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 25 108430 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 25 (108430 - 1) c) := by
  have hN : N3 47 25 = 108430 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 25 (by norm_num) (by norm_num) rcnf_unsat_47_25,
    rado3_lower 47 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
