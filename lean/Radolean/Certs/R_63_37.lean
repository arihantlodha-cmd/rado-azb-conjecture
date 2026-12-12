import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_63_37 : (rcnf 63 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_63_37.lrat") (by native_decide)

/-- `R₃(63x + 37y = 37z) = 258742`. -/
theorem rado3_63_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 63 37 258742 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 63 37 (258742 - 1) c) := by
  have hN : N3 63 37 = 258742 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 63 37 (by norm_num) (by norm_num) rcnf_unsat_63_37,
    rado3_lower 63 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
