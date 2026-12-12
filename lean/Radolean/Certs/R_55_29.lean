import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_29 : (rcnf 55 29).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_29.lrat") (by native_decide)

/-- `R₃(55x + 29y = 29z) = 172646`. -/
theorem rado3_55_29 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 29 172646 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 29 (172646 - 1) c) := by
  have hN : N3 55 29 = 172646 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 29 (by norm_num) (by norm_num) rcnf_unsat_55_29,
    rado3_lower 55 29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
