import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_57_10 : (rcnf 57 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_57_10.lrat") (by native_decide)

/-- `R₃(57x + 10y = 10z) = 189640`. -/
theorem rado3_57_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 57 10 189640 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 57 10 (189640 - 1) c) := by
  have hN : N3 57 10 = 189640 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 57 10 (by norm_num) (by norm_num) rcnf_unsat_57_10,
    rado3_lower 57 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
