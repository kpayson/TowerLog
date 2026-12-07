/-
  TowerLog/Domination.lean

  Domination:   f m n ≤ finf n   for all m, n.

  Idea: the finite product ∏_{k=1}^m L_k(n) equals exp (Σ_{k<m} log L_{k+1}(n)),
  and a partial sum of nonnegative terms is bounded by the full (summable) tsum.
                                                     (UNTESTED: see README.md)
-/
import TowerLog.Basic
import TowerLog.Convergence

open Finset

noncomputable section

namespace TowerLog

/-- Finite product as exp of a finite sum of logs. -/
lemma prod_Icc_eq_exp (n m : ℕ) :
    ∏ k ∈ Icc 1 m, L k n = Real.exp (∑ k ∈ range m, Real.log (L (k+1) n)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1), ih, Finset.sum_range_succ,
      Real.exp_add, Real.exp_log (lt_of_lt_of_le one_pos (one_le_L (m+1) n))]

/-- Domination: every f_m is bounded above by f_∞. -/
theorem f_le_finf (m n : ℕ) : f m n ≤ finf n := by
  unfold f finf logProd
  rw [prod_Icc_eq_exp]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hn
  exact (summable_logL n).sum_le_tsum (range m)
    (fun k _ => log_L_nonneg (k+1) n)

/-- Each f_m is increasing in m. -/
theorem f_mono_m (m n : ℕ) : f m n ≤ f (m+1) n := by
  unfold f
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hP : 0 ≤ ∏ k ∈ Icc 1 m, L k n :=
    Finset.prod_nonneg fun k _ => le_trans zero_le_one (one_le_L k n)
  have hL := one_le_L (m+1) n
  refine mul_le_mul_of_nonneg_left ?_ hn
  nlinarith

/-- f_∞(n) ≥ n. -/
theorem le_finf (n : ℕ) : (n : ℝ) ≤ finf n := by
  have h := f_le_finf 0 n
  simpa [f] using h

end TowerLog

end
