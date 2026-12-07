/-
  TowerLog/Summability.lean

  Main analytic argument: any F dominating every f_m has Summable (1 / F n).
    S2: derivative formula and mean-value step
    S3: block sums over [T j, T (j+1))
    S5: assembly                                   (UNTESTED: see README.md)
-/
import TowerLog.Basic

open Finset

noncomputable section

namespace TowerLog

/-! ### S2: derivative of lg^(j+1) -/

lemma hasDerivAt_lgIter_one {x : ℝ} (hx : 1 ≤ x) :
    HasDerivAt (lgIter 1) (x⁻¹ / Real.log 2) x := by
  have e : lgIter 1 = fun y => Real.log y / Real.log 2 := by
    funext y; simp [lgIter, Real.logb]
  rw [e]
  exact (Real.hasDerivAt_log (lt_of_lt_of_le one_pos hx).ne').div_const _

/-- d/dx lg^(j+1) x = 1 / ((ln 2)^(j+1) * g_j x)  for x ≥ T j. -/
theorem hasDerivAt_lgIter (j : ℕ) :
    ∀ x : ℝ, (T j : ℝ) ≤ x →
      HasDerivAt (lgIter (j+1)) (1 / ((Real.log 2) ^ (j+1) * g j x)) x := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : Real.log 2 ≠ 0 := hlog2.ne'
  induction j with
  | zero =>
    intro x hx
    have hx1 : (1 : ℝ) ≤ x := by simpa [T] using hx
    have hx0 : x ≠ 0 := (lt_of_lt_of_le one_pos hx1).ne'
    have hg : g 0 x = x := by simp [g]
    refine (hasDerivAt_lgIter_one hx1).congr_deriv ?_
    rw [hg]
    field_simp
  | succ j ih =>
    intro x hx
    have hxj : (T j : ℝ) ≤ x :=
      le_trans (by exact_mod_cast T_strictMono.monotone (Nat.le_succ j)) hx
    have hd := ih x hxj
    have hL : 1 ≤ lgIter (j+1) x := one_le_lgIter (le_refl (j+1)) hx
    have hL0 : lgIter (j+1) x ≠ 0 := (lt_of_lt_of_le one_pos hL).ne'
    have hGne : g j x ≠ 0 := (lt_of_lt_of_le one_pos (one_le_g hxj)).ne'
    have hfun : lgIter (j+1+1) = fun y => Real.log (lgIter (j+1) y) / Real.log 2 := by
      funext y; simp [lgIter, Real.logb]
    rw [hfun]
    refine ((hd.log hL0).div_const (Real.log 2)).congr_deriv ?_
    rw [g_succ]
    field_simp
    ring

/-- Mean-value step:  1/g_j(n) ≤ (ln 2)^(j+1) * (lg^(j+1) n - lg^(j+1) (n-1)). -/
lemma step (j n : ℕ) (hn : T j + 1 ≤ n) :
    1 / g j (n : ℝ) ≤ (Real.log 2) ^ (j+1) *
      (lgIter (j+1) (n : ℝ) - lgIter (j+1) ((n : ℝ) - 1)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hApos : 0 < (Real.log 2) ^ (j+1) := pow_pos hlog2 _
  have hAne : (Real.log 2) ^ (j+1) ≠ 0 := hApos.ne'
  have hTn : (T j : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hTn' : (T j : ℝ) ≤ n := by linarith
  have hder : ∀ x ∈ Set.Icc ((n : ℝ) - 1) n,
      HasDerivAt (lgIter (j+1)) (1 / ((Real.log 2) ^ (j+1) * g j x)) x :=
    fun x hx => hasDerivAt_lgIter j x (by linarith [hx.1])
  have hcont : ContinuousOn (lgIter (j+1)) (Set.Icc ((n : ℝ) - 1) n) :=
    fun x hx => (hder x hx).continuousAt.continuousWithinAt
  obtain ⟨c, hc, hcval⟩ := exists_hasDerivAt_eq_slope (lgIter (j+1))
    (fun x => 1 / ((Real.log 2) ^ (j+1) * g j x)) (by linarith : (n : ℝ) - 1 < n) hcont
    (fun x hx => hder x ⟨hx.1.le, hx.2.le⟩)
  rw [show (n : ℝ) - ((n : ℝ) - 1) = 1 by ring, div_one] at hcval
  have hTc : (T j : ℝ) ≤ c := by linarith [hc.1]
  have hGc : 0 < (Real.log 2) ^ (j+1) * g j c :=
    mul_pos hApos (lt_of_lt_of_le one_pos (one_le_g hTc))
  have hGn : 0 < g j (n : ℝ) := lt_of_lt_of_le one_pos (one_le_g hTn')
  have hGne : g j (n : ℝ) ≠ 0 := hGn.ne'
  have hanti : 1 / ((Real.log 2) ^ (j+1) * g j (n : ℝ)) ≤
      1 / ((Real.log 2) ^ (j+1) * g j c) :=
    one_div_le_one_div_of_le hGc
      (mul_le_mul_of_nonneg_left (g_mono hTc hc.2.le) hApos.le)
  calc 1 / g j (n : ℝ)
      = (Real.log 2) ^ (j+1) * (1 / ((Real.log 2) ^ (j+1) * g j (n : ℝ))) := by
        field_simp
    _ ≤ (Real.log 2) ^ (j+1) *
          (lgIter (j+1) (n : ℝ) - lgIter (j+1) ((n : ℝ) - 1)) := by
        apply mul_le_mul_of_nonneg_left _ hApos.le
        exact le_trans hanti (le_of_eq hcval)

/-! ### S3: block sums -/

lemma step' (j m : ℕ) (hm : T j ≤ m) :
    1 / g j ((m + 1 : ℕ) : ℝ) ≤ (Real.log 2) ^ (j+1) *
      (lgIter (j+1) ((m + 1 : ℕ) : ℝ) - lgIter (j+1) (m : ℝ)) := by
  have h := step j (m + 1) (by omega)
  have e : (((m + 1 : ℕ) : ℝ) - 1) = (m : ℝ) := by push_cast; ring
  rwa [e] at h

lemma block_partial (j : ℕ) : ∀ M : ℕ, T j ≤ M →
    ∑ n ∈ Ico (T j) (M + 1), 1 / g j (n : ℝ) ≤
      1 / (T j : ℝ) + (Real.log 2) ^ (j+1) *
        (lgIter (j+1) (M : ℝ) - lgIter (j+1) (T j : ℝ)) := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base =>
    have hIco : Finset.Ico (T j) (T j + 1) = {T j} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
    rw [hIco, Finset.sum_singleton]
    have hpos : (0 : ℝ) < T j := by exact_mod_cast T_pos j
    have h1 : 1 / g j (T j : ℝ) ≤ 1 / (T j : ℝ) :=
      one_div_le_one_div_of_le hpos (le_g le_rfl)
    simpa using h1
  | succ M hM ih =>
    rw [Finset.sum_Ico_succ_top (by omega : T j ≤ M + 1)]
    have h := step' j M hM
    linarith

theorem block_sum (j : ℕ) :
    ∑ n ∈ Ico (T j) (T (j+1)), 1 / g j (n : ℝ) ≤
      1 / (T j : ℝ) + (Real.log 2) ^ (j+1) := by
  have hlt : T j < T (j+1) := T_strictMono (Nat.lt_succ_self j)
  obtain ⟨M, hM⟩ : ∃ M, T (j+1) = M + 1 :=
    ⟨T (j+1) - 1, by have := T_pos (j+1); omega⟩
  have hjM : T j ≤ M := by omega
  have hMT : (T j : ℝ) ≤ M := by exact_mod_cast hjM
  have hMle : (M : ℝ) ≤ T (j+1) := by
    have : ((T (j+1) : ℕ) : ℝ) = M + 1 := by exact_mod_cast hM
    linarith
  have hA : 0 ≤ (Real.log 2) ^ (j+1) := pow_nonneg (Real.log_nonneg (by norm_num)) _
  have h1 : lgIter j (T j : ℝ) = 1 := by
    rw [lgIter_T j j le_rfl, Nat.sub_self]; simp [T]
  have hφT : lgIter (j+1) (T j : ℝ) = 0 := by
    show Real.logb 2 (lgIter j (T j : ℝ)) = 0
    rw [h1, Real.logb_one]
  have h2 : lgIter (j+1) (T (j+1) : ℝ) = 1 := by
    rw [lgIter_T (j+1) (j+1) le_rfl, Nat.sub_self]; simp [T]
  have hφM : lgIter (j+1) (M : ℝ) ≤ 1 := by
    have := lgIter_succ_mono hMT hMle
    rwa [h2] at this
  have h := block_partial j M hjM
  rw [hM]
  rw [hφT, sub_zero] at h
  linarith [mul_le_of_le_one_right hA hφM]

/-! ### S5: assembly -/

lemma geom_bound (j : ℕ) :
    1 / (T j : ℝ) + (Real.log 2) ^ (j+1) ≤ (1/2 : ℝ) ^ j + (3/4 : ℝ) ^ (j+1) := by
  have h1 : 1 / (T j : ℝ) ≤ (1/2 : ℝ) ^ j := by
    have h2 : (2 : ℝ) ^ j ≤ T j := by exact_mod_cast T_ge_two_pow j
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    calc 1 / (T j : ℝ) ≤ 1 / 2 ^ j := one_div_le_one_div_of_le hp h2
      _ = (1/2 : ℝ) ^ j := by rw [one_div_pow]
  have h3 : Real.log 2 ≤ 3/4 := by
    have := Real.log_two_lt_d9
    norm_num at this
    linarith
  have h4 : (Real.log 2) ^ (j+1) ≤ (3/4 : ℝ) ^ (j+1) :=
    pow_le_pow_left (Real.log_nonneg (by norm_num)) h3 _  -- ⚠ may be pow_le_pow_left₀
  linarith

lemma sum_B (J : ℕ) : ∑ j ∈ range J, ((1/2 : ℝ) ^ j + (3/4 : ℝ) ^ (j+1)) ≤ 5 := by
  rw [Finset.sum_add_distrib]
  have h1 : ∑ j ∈ range J, (1/2 : ℝ) ^ j ≤ 2 := sum_geometric_two_le J
  have h2 : ∀ K : ℕ, ∑ j ∈ range K, (3/4 : ℝ) ^ (j+1) ≤ 3 - 3 * (3/4 : ℝ) ^ K := by
    intro K
    induction K with
    | zero => simp
    | succ K ih =>
      have e : (3/4 : ℝ) ^ (K+1) = (3/4 : ℝ) ^ K * (3/4) := pow_succ _ _
      rw [Finset.sum_range_succ]
      linarith
  linarith [h2 J, pow_nonneg (by norm_num : (0 : ℝ) ≤ 3/4) J]

theorem blocks_bound (F : ℕ → ℝ) (hF : ∀ m n, f m n ≤ F n) (J : ℕ) :
    ∑ n ∈ Ico (T 0) (T J), 1 / F n ≤
      ∑ j ∈ range J, ((1/2 : ℝ) ^ j + (3/4 : ℝ) ^ (j+1)) := by
  induction J with
  | zero => simp
  | succ J ih =>
    have h1 : T 0 ≤ T J := T_strictMono.monotone (Nat.zero_le J)
    have h2 : T J ≤ T (J+1) := T_strictMono.monotone (Nat.le_succ J)
    have hc : ∑ n ∈ Ico (T 0) (T J), 1 / F n + ∑ n ∈ Ico (T J) (T (J+1)), 1 / F n
        = ∑ n ∈ Ico (T 0) (T (J+1)), 1 / F n := Finset.sum_Ico_consecutive _ h1 h2
    have hblock : ∑ n ∈ Ico (T J) (T (J+1)), 1 / F n ≤
        (1/2 : ℝ) ^ J + (3/4 : ℝ) ^ (J+1) := by
      calc ∑ n ∈ Ico (T J) (T (J+1)), 1 / F n
          ≤ ∑ n ∈ Ico (T J) (T (J+1)), 1 / g J (n : ℝ) := by
            apply Finset.sum_le_sum
            intro n hn
            have hnJ : T J ≤ n := (Finset.mem_Ico.1 hn).1
            have hgpos : 0 < g J (n : ℝ) :=
              lt_of_lt_of_le one_pos (one_le_g (by exact_mod_cast hnJ))
            exact one_div_le_one_div_of_le hgpos (le_trans (g_le_f hnJ) (hF J n))
        _ ≤ 1 / (T J : ℝ) + (Real.log 2) ^ (J+1) := block_sum J
        _ ≤ (1/2 : ℝ) ^ J + (3/4 : ℝ) ^ (J+1) := geom_bound J
    rw [Finset.sum_range_succ]
    linarith

/-- Main theorem: any F dominating every f_m has summable reciprocals. -/
theorem summable_inv_of_dominates (F : ℕ → ℝ) (hF : ∀ m n, f m n ≤ F n) :
    Summable (fun n => 1 / F n) := by
  have hnn : ∀ n, 0 ≤ F n := fun n =>
    le_trans (Nat.cast_nonneg n) (by simpa [f] using hF 0 n)
  refine summable_of_sum_range_le (c := 1 / F 0 + 5)
    (fun n => one_div_nonneg.2 (hnn n)) ?_
  intro N
  have hTN : N ≤ T N := T_strictMono.id_le N
  calc ∑ n ∈ range N, 1 / F n
      ≤ ∑ n ∈ range (T N), 1 / F n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.2 hTN)
          (fun n _ _ => one_div_nonneg.2 (hnn n))
    _ = 1 / F 0 + ∑ n ∈ Ico (T 0) (T N), 1 / F n := by
        rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (T_pos N)]
        try rfl
    _ ≤ 1 / F 0 + 5 := by
        have h := blocks_bound F hF N
        linarith [sum_B N]

end TowerLog

end
