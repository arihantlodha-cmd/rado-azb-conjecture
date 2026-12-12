import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_32 : (rcnf 55 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_32.lrat") (by native_decide)

/-- `R₃(55x + 32y = 32z) = 172976`. -/
theorem rado3_55_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 32 172976 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 32 (172976 - 1) c) := by
  have hN : N3 55 32 = 172976 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 32 (by norm_num) (by norm_num) rcnf_unsat_55_32,
    rado3_lower 55 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
