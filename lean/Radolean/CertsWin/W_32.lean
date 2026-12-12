import Radolean.Window

open Std.Sat

namespace Rado.Win

theorem wcnf_unsat_32 : (wcnf 32 100 2).Unsat :=
  Std.Tactic.BVDecide.Reflect.verifyCert_correct _ (include_str "../../certs_win/w_32.lrat") (by native_decide)

/-- Window light lemma for `D = 32` on `[0, 100]`: one of the colours `0, 1` occurs at most twice among
`f 2, …, f (100 - 2)`. -/
theorem window_32 (F P : ℕ → ℕ) (hF : ∀ j, F j < 3) (hP : ∀ u, P u < 3)
    (hg : ∀ i j, i < j → j ≤ 100 → ¬ (F i = F j ∧ F j = P (j - i)))
    (hlt : ∀ u, 1 ≤ u → u < 32 → P u ≠ 2) (hD2 : P 32 = 2)
    (h0 : ∃ u, 1 ≤ u ∧ u < 32 ∧ P u = 0) (h1 : ∃ u, 1 ≤ u ∧ u < 32 ∧ P u = 1) :
    cnt F 2 0 (nI 100 2) ≤ 2 ∨ cnt F 2 1 (nI 100 2) ≤ 2 :=
  window_of_unsat 32 100 2 wcnf_unsat_32 F P hF hP hg (by norm_num) hlt hD2 h0 h1 (by norm_num)

end Rado.Win
