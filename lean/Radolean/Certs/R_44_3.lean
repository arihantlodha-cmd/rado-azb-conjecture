import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_3 : (rcnf 44 3).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_3.lrat") (by native_decide)

/-- `R₃(44x + 3y = 3z) = 87429`. -/
theorem rado3_44_3 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 3 87429 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 3 (87429 - 1) c) := by
  have hN : N3 44 3 = 87429 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 3 (by norm_num) (by norm_num) rcnf_unsat_44_3,
    rado3_lower 44 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
