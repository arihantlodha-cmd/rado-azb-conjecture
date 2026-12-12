import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_14 : (wcnf 14 46 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_14.lrat") (by native_decide)

/-- Window light lemma for `D = 14` on `[0, 46]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (46 - 2)`. -/
theorem window_14 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 46 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 14 → P u ≠ 2) (hD2 : P 14 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 14 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 14 ∧ P u = 1) :
    cnt F 2 0 (nI 46 2) ≤ 2 ∨ cnt F 2 1 (nI 46 2) ≤ 2 :=
  window_of_unsat 14 46 2 wcnf_unsat_14 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
