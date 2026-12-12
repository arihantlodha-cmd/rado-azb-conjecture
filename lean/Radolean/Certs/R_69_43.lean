import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_43 : (rcnf 69 43).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_43.lrat") (by native_decide)

/-- `R₃(69x + 43y = 43z) = 339274`. -/
theorem rado3_69_43 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 43 339274 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 43 (339274 - 1) c) := by
  have hN : N3 69 43 = 339274 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 43 (by norm_num) (by norm_num) rcnf_unsat_69_43,
    rado3_lower 69 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
