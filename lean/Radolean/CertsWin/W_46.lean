import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_46 : (wcnf 46 142 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_46.lrat") (by native_decide)

/-- Window light lemma for `D = 46` on `[0, 142]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (142 - 2)`. -/
theorem window_46 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 142 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 46 → P u ≠ 2) (hD2 : P 46 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 46 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 46 ∧ P u = 1) :
    cnt F 2 0 (nI 142 2) ≤ 2 ∨ cnt F 2 1 (nI 142 2) ≤ 2 :=
  window_of_unsat 46 142 2 wcnf_unsat_46 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
