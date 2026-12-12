import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_26 : (rcnf 63 26).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_26.lrat") (by native_decide)

/-- `R₃(63x + 26y = 26z) = 257356`. -/
theorem rado3_63_26 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 26 257356 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 26 (257356 - 1) c) := by
  have hN : N3 63 26 = 257356 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 26 (by norm_num) (by norm_num) rcnf_unsat_63_26,
    rado3_lower 63 26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
