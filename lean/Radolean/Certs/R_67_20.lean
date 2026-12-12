import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_67_20 : (rcnf 67 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_67_20.lrat") (by native_decide)

/-- `R₃(67x + 20y = 20z) = 308000`. -/
theorem rado3_67_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 67 20 308000 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 67 20 (308000 - 1) c) := by
  have hN : N3 67 20 = 308000 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 67 20 (by norm_num) (by norm_num) rcnf_unsat_67_20,
    rado3_lower 67 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
