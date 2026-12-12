import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_44_19 : (rcnf 44 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_44_19.lrat") (by native_decide)

/-- `R₃(44x + 19y = 19z) = 88837`. -/
theorem rado3_44_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 44 19 88837 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 44 19 (88837 - 1) c) := by
  have hN : N3 44 19 = 88837 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 44 19 (by norm_num) (by norm_num) rcnf_unsat_44_19,
    rado3_lower 44 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
