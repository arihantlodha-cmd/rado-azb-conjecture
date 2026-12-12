import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_31 : (rcnf 71 31).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_31.lrat") (by native_decide)

/-- `R₃(71x + 31y = 31z) = 367426`. -/
theorem rado3_71_31 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 31 367426 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 31 (367426 - 1) c) := by
  have hN : N3 71 31 = 367426 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 31 (by norm_num) (by norm_num) rcnf_unsat_71_31,
    rado3_lower 71 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
