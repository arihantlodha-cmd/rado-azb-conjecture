import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_69_38 : (rcnf 69 38).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_69_38.lrat") (by native_decide)

/-- `R₃(69x + 38y = 38z) = 338584`. -/
theorem rado3_69_38 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 69 38 338584 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 69 38 (338584 - 1) c) := by
  have hN : N3 69 38 = 338584 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 69 38 (by norm_num) (by norm_num) rcnf_unsat_69_38,
    rado3_lower 69 38 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
