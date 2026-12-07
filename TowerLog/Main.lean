/-
  TowerLog/Main.lean

  Final theorem: Σ 1 / f_∞(n) converges.
  (In Lean `1 / 0 = 0`, so the n = 0 term, where f_∞(0) = 0, contributes 0.)
                                                     (UNTESTED: see README.md)
-/
import TowerLog.Basic
import TowerLog.Summability
import TowerLog.Convergence
import TowerLog.Domination

noncomputable section

namespace TowerLog

theorem summable_inv_finf : Summable (fun n : ℕ => 1 / finf n) :=
  summable_inv_of_dominates finf f_le_finf

end TowerLog

end
