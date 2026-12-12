import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_21 : (rcnf 71 21).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_21.lrat") (by native_decide)

/-- `R₃(71x + 21y = 21z) = 366006`. -/
theorem rado3_71_21 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 21 366006 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 21 (366006 - 1) c) := by
  have hN : N3 71 21 = 366006 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 21 (by norm_num) (by norm_num) rcnf_unsat_71_21,
    rado3_lower 71 21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
