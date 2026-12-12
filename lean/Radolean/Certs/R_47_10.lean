import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_10 : (rcnf 47 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_10.lrat") (by native_decide)

/-- `R₃(47x + 10y = 10z) = 107020`. -/
theorem rado3_47_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 10 107020 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 10 (107020 - 1) c) := by
  have hN : N3 47 10 = 107020 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 10 (by norm_num) (by norm_num) rcnf_unsat_47_10,
    rado3_lower 47 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
