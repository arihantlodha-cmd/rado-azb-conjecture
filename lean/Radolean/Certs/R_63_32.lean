import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_32 : (rcnf 63 32).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_32.lrat") (by native_decide)

/-- `R₃(63x + 32y = 32z) = 258112`. -/
theorem rado3_63_32 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 32 258112 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 32 (258112 - 1) c) := by
  have hN : N3 63 32 = 258112 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 32 (by norm_num) (by norm_num) rcnf_unsat_63_32,
    rado3_lower 63 32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
