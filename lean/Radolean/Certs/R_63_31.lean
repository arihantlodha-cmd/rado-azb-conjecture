import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_31 : (rcnf 63 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_31.lrat") (by native_decide)

/-- `R₃(63x + 31y = 31z) = 257986`. -/
theorem rado3_63_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 31 257986 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 31 (257986 - 1) c) := by
  have hN : N3 63 31 = 257986 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 31 (by norm_num) (by norm_num) rcnf_unsat_63_31,
    rado3_lower 63 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
