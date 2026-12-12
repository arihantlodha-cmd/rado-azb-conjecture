import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_4 : (rcnf 69 4).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_4.lrat") (by native_decide)

/-- `R₃(69x + 4y = 4z) = 333892`. -/
theorem rado3_69_4 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 4 333892 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 4 (333892 - 1) c) := by
  have hN : N3 69 4 = 333892 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 4 (by norm_num) (by norm_num) rcnf_unsat_69_4,
    rado3_lower 69 4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
