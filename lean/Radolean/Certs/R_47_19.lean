import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_19 : (rcnf 47 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_19.lrat") (by native_decide)

/-- `R₃(47x + 19y = 19z) = 107866`. -/
theorem rado3_47_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 19 107866 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 19 (107866 - 1) c) := by
  have hN : N3 47 19 = 107866 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 19 (by norm_num) (by norm_num) rcnf_unsat_47_19,
    rado3_lower 47 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
