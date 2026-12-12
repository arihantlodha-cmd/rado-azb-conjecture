import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_61_37 : (rcnf 61 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_61_37.lrat") (by native_decide)

/-- `R₃(61x + 37y = 37z) = 235278`. -/
theorem rado3_61_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 61 37 235278 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 61 37 (235278 - 1) c) := by
  have hN : N3 61 37 = 235278 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 61 37 (by norm_num) (by norm_num) rcnf_unsat_61_37,
    rado3_lower 61 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
