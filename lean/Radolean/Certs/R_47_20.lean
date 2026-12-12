import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_47_20 : (rcnf 47 20).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_47_20.lrat") (by native_decide)

/-- `R₃(47x + 20y = 20z) = 107960`. -/
theorem rado3_47_20 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 47 20 107960 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 47 20 (107960 - 1) c) := by
  have hN : N3 47 20 = 107960 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 47 20 (by norm_num) (by norm_num) rcnf_unsat_47_20,
    rado3_lower 47 20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
