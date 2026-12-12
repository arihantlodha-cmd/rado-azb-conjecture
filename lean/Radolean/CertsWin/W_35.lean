import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_35 : (wcnf 35 109 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_35.lrat") (by native_decide)

/-- Window light lemma for `D = 35` on `[0, 109]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (109 - 2)`. -/
theorem window_35 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 109 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 35 → P u ≠ 2) (hD2 : P 35 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 35 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 35 ∧ P u = 1) :
    cnt F 2 0 (nI 109 2) ≤ 2 ∨ cnt F 2 1 (nI 109 2) ≤ 2 :=
  window_of_unsat 35 109 2 wcnf_unsat_35 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
