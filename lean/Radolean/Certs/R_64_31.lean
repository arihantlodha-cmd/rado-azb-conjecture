import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_64_31 : (rcnf 64 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_64_31.lrat") (by native_decide)

/-- `R₃(64x + 31y = 31z) = 270273`. -/
theorem rado3_64_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 64 31 270273 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 64 31 (270273 - 1) c) := by
  have hN : N3 64 31 = 270273 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 64 31 (by norm_num) (by norm_num) rcnf_unsat_64_31,
    rado3_lower 64 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
