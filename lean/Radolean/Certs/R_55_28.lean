import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_55_28 : (rcnf 55 28).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_55_28.lrat") (by native_decide)

/-- `R₃(55x + 28y = 28z) = 172536`. -/
theorem rado3_55_28 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 55 28 172536 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 55 28 (172536 - 1) c) := by
  have hN : N3 55 28 = 172536 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 55 28 (by norm_num) (by norm_num) rcnf_unsat_55_28,
    rado3_lower 55 28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
