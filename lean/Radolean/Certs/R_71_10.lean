import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_71_10 : (rcnf 71 10).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_71_10.lrat") (by native_decide)

/-- `R₃(71x + 10y = 10z) = 364444`. -/
theorem rado3_71_10 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 71 10 364444 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 71 10 (364444 - 1) c) := by
  have hN : N3 71 10 = 364444 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 71 10 (by norm_num) (by norm_num) rcnf_unsat_71_10,
    rado3_lower 71 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
