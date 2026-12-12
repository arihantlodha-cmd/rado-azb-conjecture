import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_2 : (rcnf 27 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_2.lrat") (by native_decide)

/-- `R₃(27x + 2y = 2z) = 20548`. -/
theorem rado3_27_2 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 2 20548 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 2 (20548 - 1) c) := by
  have hN : N3 27 2 = 20548 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 2 (by norm_num) (by norm_num) rcnf_unsat_27_2,
    rado3_lower 27 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
