/-
  TowerLog/Convergence.lean

  Convergence of the infinite product  ∏_{k ≥ 1} L_k(n)  for each fixed n.

  Key estimate:   1 ≤ L_k(n) ≤ 1 + 2n / T k      (k ≥ 1)
  Since Σ 1/T k converges, Σ log L_k(n) converges.  We therefore DEFINE

      finf n = n * exp (∑' k, log (L (k+1) n))

  which is the value of  n * ∏_{k ≥ 1} L_k(n)  (all factors are ≥ 1, hence positive).
  Working with exp-of-sum-of-logs avoids Mathlib's multiplicative `tprod` API.
                                                     (UNTESTED: see README.md)
-/
import TowerLog.Basic

open Finset

noncomputable section

namespace TowerLog

/-- lg(a + d) ≤ lg a + 2 d / a   for a > 0, d ≥ 0. -/
lemma logb_add_le {a d : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    Real.logb 2 (a + d) ≤ Real.logb 2 a + 2 * (d / a) := by
  have hl : (1/2 : ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9
    norm_num at this
    linarith
  have hx : 0 ≤ d / a := div_nonneg hd ha.le
  have h1 : Real.log (a + d) - Real.log a ≤ d / a := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (a + d) / a by positivity)
    rw [Real.log_div (by positivity) ha.ne'] at h
    have e : (a + d) / a - 1 = d / a := by field_simp; ring
    linarith
  have e2 : Real.logb 2 (a + d) - Real.logb 2 a
      = (Real.log (a + d) - Real.log a) / Real.log 2 := by
    unfold Real.logb; ring
  have h3 : (Real.log (a + d) - Real.log a) / Real.log 2 ≤ 2 * (d / a) := by
    rw [div_le_iff₀ (by linarith)]   -- ⚠ older Mathlib: div_le_iff
    nlinarith [mul_nonneg hx (sub_nonneg.2 hl)]
  linarith

/-- For 1 ≤ i ≤ k:  lg^(i)(T k + n) ≤ T (k - i) + 2n / T k. -/
lemma lgIter_T_add_le (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ i, 1 ≤ i → i ≤ k →
      lgIter i ((T k : ℝ) + n) ≤ (T (k - i) : ℝ) + 2 * n / T k := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base =>
    intro hik
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have hT : (0 : ℝ) < T (m+1) := by exact_mod_cast T_pos _
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h := logb_add_le hT hn
    rw [logb_T] at h
    have e : m + 1 - 1 = m := by omega
    have e2 : 2 * (n : ℝ) / T (m+1) = 2 * (n / T (m+1)) := by ring
    show Real.logb 2 ((T (m+1) : ℝ) + n) ≤ (T (m + 1 - 1) : ℝ) + 2 * n / T (m+1)
    rw [e, e2]
    exact h
  | succ i hi ih =>
    intro hik
    have hik' : i ≤ k := by omega
    have h := ih hik'
    have hx : (T k : ℝ) ≤ (T k : ℝ) + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hlow := (lgIter_mono_ge i hik' hx le_rfl).2
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hm' : k - (i + 1) = m := by omega
    have hTpos : (0 : ℝ) < T (m+1) := by exact_mod_cast T_pos _
    have hT2 : (2 : ℝ) ≤ T (m+1) := by exact_mod_cast T_two_le (by omega : 1 ≤ m + 1)
    rw [hm] at h hlow
    set a := lgIter i ((T k : ℝ) + n) with ha
    have hd : 0 ≤ a - T (m+1) := by linarith
    have key := logb_add_le hTpos hd
    have e : (T (m+1) : ℝ) + (a - T (m+1)) = a := by ring
    rw [e, logb_T] at key
    have hsmall : 2 * ((a - T (m+1)) / T (m+1)) ≤ a - T (m+1) := by
      rw [← mul_div_assoc, div_le_iff₀ hTpos]
      nlinarith [mul_nonneg hd (sub_nonneg.2 hT2)]
    show Real.logb 2 a ≤ (T (k - (i + 1)) : ℝ) + 2 * n / T k
    rw [hm']
    linarith

/-- Upper bound  L_k(n) ≤ 1 + 2n / T k  for k ≥ 1. -/
lemma L_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : L k n ≤ 1 + 2 * n / T k := by
  have h := lgIter_T_add_le n hk k hk le_rfl
  have e0 : ((T (k - k) : ℕ) : ℝ) = 1 := by rw [Nat.sub_self]; simp [T]
  rw [e0] at h
  exact h

lemma log_L_nonneg (k n : ℕ) : 0 ≤ Real.log (L k n) :=
  Real.log_nonneg (one_le_L k n)

lemma log_L_le {k : ℕ} (hk : 1 ≤ k) (n : ℕ) : Real.log (L k n) ≤ 2 * n / T k := by
  have hpos : 0 < L k n := lt_of_lt_of_le one_pos (one_le_L k n)
  have h1 := Real.log_le_sub_one_of_pos hpos
  have h2 := L_le hk n
  linarith

lemma two_div_T_le (n k : ℕ) : 2 * (n : ℝ) / T (k+1) ≤ n * (1/2 : ℝ) ^ k := by
  have h : (2 : ℝ) ^ (k+1) ≤ T (k+1) := by exact_mod_cast T_ge_two_pow (k+1)
  have hp : (0 : ℝ) < 2 ^ (k+1) := by positivity
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  calc 2 * (n : ℝ) / T (k+1) ≤ 2 * n / 2 ^ (k+1) := by gcongr
    _ = n * (1/2 : ℝ) ^ k := by
        rw [one_div_pow, pow_succ]
        field_simp

/-- For each n, Σ_k log L_{k+1}(n) converges. -/
theorem summable_logL (n : ℕ) : Summable (fun k : ℕ => Real.log (L (k+1) n)) := by
  refine Summable.of_nonneg_of_le (fun k => log_L_nonneg _ _) (fun k => ?_)
    (summable_geometric_two.mul_left (n : ℝ))
  exact le_trans (log_L_le (by omega) n) (two_div_T_le n k)

/-- log of the infinite product ∏_{k ≥ 1} L_k(n). -/
def logProd (n : ℕ) : ℝ := ∑' k : ℕ, Real.log (L (k+1) n)

lemma logProd_nonneg (n : ℕ) : 0 ≤ logProd n :=
  tsum_nonneg (fun k => log_L_nonneg _ _)

/-- f_∞(n) = n * ∏_{k ≥ 1} L_k(n)   (as  n * exp (Σ log L_k(n)) ). -/
def finf (n : ℕ) : ℝ := (n : ℝ) * Real.exp (logProd n)

lemma finf_nonneg (n : ℕ) : 0 ≤ finf n :=
  mul_nonneg (Nat.cast_nonneg n) (Real.exp_pos _).le

/-
  OPTIONAL (uncomment if your Mathlib has `Real.rexp_tsum_eq_tprod`):
  identifies `finf` with the literal infinite product.

  lemma finf_eq_tprod (n : ℕ) : finf n = (n : ℝ) * ∏' k : ℕ, L (k+1) n := by
    unfold finf logProd
    rw [Real.rexp_tsum_eq_tprod (fun k => lt_of_lt_of_le one_pos (one_le_L _ _))
      (summable_logL n)]
-/

end TowerLog

end
