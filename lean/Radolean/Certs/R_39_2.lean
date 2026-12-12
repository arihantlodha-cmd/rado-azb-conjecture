import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_39_2 : (rcnf 39 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_39_2.lrat") (by native_decide)

/-- `R₃(39x + 2y = 2z) = 61036`. -/
theorem rado3_39_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 39 2 61036 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 39 2 (61036 - 1) c) := by
  have hN : N3 39 2 = 61036 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 39 2 (by norm_num) (by norm_num) rcnf_unsat_39_2,
    rado3_lower 39 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
