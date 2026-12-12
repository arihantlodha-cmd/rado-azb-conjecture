import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_21_4 : (rcnf 21 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_21_4.lrat") (by native_decide)

/-- `R₃(21x + 4y = 4z) = 9892`. -/
theorem rado3_21_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 21 4 9892 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 21 4 (9892 - 1) c) := by
  have hN : N3 21 4 = 9892 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 21 4 (by norm_num) (by norm_num) rcnf_unsat_21_4,
    rado3_lower 21 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
