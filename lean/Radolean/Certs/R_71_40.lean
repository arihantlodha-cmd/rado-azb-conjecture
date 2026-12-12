import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_40 : (rcnf 71 40).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_40.lrat") (by native_decide)

/-- `R₃(71x + 40y = 40z) = 368704`. -/
theorem rado3_71_40 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 40 368704 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 40 (368704 - 1) c) := by
  have hN : N3 71 40 = 368704 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 40 (by norm_num) (by norm_num) rcnf_unsat_71_40,
    rado3_lower 71 40 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
