import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_58_7 : (rcnf 58 7).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_58_7.lrat") (by native_decide)

/-- `R₃(58x + 7y = 7z) = 199347`. -/
theorem rado3_58_7 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 58 7 199347 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 58 7 (199347 - 1) c) := by
  have hN : N3 58 7 = 199347 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 58 7 (by norm_num) (by norm_num) rcnf_unsat_58_7,
    rado3_lower 58 7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
