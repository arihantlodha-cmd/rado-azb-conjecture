import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_19 : (rcnf 63 19).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_19.lrat") (by native_decide)

/-- `R₃(63x + 19y = 19z) = 256474`. -/
theorem rado3_63_19 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 19 256474 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 19 (256474 - 1) c) := by
  have hN : N3 63 19 = 256474 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 19 (by norm_num) (by norm_num) rcnf_unsat_63_19,
    rado3_lower 63 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
