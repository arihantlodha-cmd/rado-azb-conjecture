import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_13 : (rcnf 63 13).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_13.lrat") (by native_decide)

/-- `R₃(63x + 13y = 13z) = 255718`. -/
theorem rado3_63_13 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 13 255718 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 13 (255718 - 1) c) := by
  have hN : N3 63 13 = 255718 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 13 (by norm_num) (by norm_num) rcnf_unsat_63_13,
    rado3_lower 63 13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
