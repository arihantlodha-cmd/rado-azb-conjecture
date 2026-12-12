import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_27_8 : (rcnf 27 8).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_27_8.lrat") (by native_decide)

/-- `R₃(27x + 8y = 8z) = 20872`. -/
theorem rado3_27_8 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 27 8 20872 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 27 8 (20872 - 1) c) := by
  have hN : N3 27 8 = 20872 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 27 8 (by norm_num) (by norm_num) rcnf_unsat_27_8,
    rado3_lower 27 8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
