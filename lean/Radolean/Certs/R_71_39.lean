import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_39 : (rcnf 71 39).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_39.lrat") (by native_decide)

/-- `R₃(71x + 39y = 39z) = 368562`. -/
theorem rado3_71_39 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 39 368562 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 39 (368562 - 1) c) := by
  have hN : N3 71 39 = 368562 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 39 (by norm_num) (by norm_num) rcnf_unsat_71_39,
    rado3_lower 71 39 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
