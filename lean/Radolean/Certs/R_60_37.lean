import Radolean.Upper

open Std.Sat

namespace Rado

theorem rcnf_unsat_60_37 : (rcnf 60 37).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs/r_60_37.lrat") (by native_decide)

/-- `R₃(60x + 37y = 37z) = 224101`. -/
theorem rado3_60_37 :
    (∀ c : ℕ → ℕ, (∀ t, c t < 3) → ¬ Good 60 37 224101 c) ∧
    (∃ c : ℕ → ℕ, (∀ t, c t < 3) ∧ Good 60 37 (224101 - 1) c) := by
  have hN : N3 60 37 = 224101 := by norm_num [N3]
  rw [← hN]
  exact ⟨upper_of_unsat 60 37 (by norm_num) (by norm_num) rcnf_unsat_60_37,
    rado3_lower 60 37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

end Rado
