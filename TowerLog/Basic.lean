/-
  TowerLog/Basic.lean

  Definitions and elementary lemmas for the sequence

      f_m(n) = n * lg(n+2) * lg(lg(n+4)) * lg(lg(lg(n+16))) * ...

  with tower offsets T k = 2 ↑↑ k.   (UNTESTED: see README.md)
-/
import Mathlib

open Finset

noncomputable section

namespace TowerLog

/-- Tower: T 0 = 1, T (k+1) = 2 ^ T k. -/
def T : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 ^ T k

/-- k-fold iterated base-2 logarithm. -/
def lgIter : ℕ → ℝ → ℝ
  | 0, x => x
  | k+1, x => Real.logb 2 (lgIter k x)

/-- Offset factor  L_k(n) = lg^(k)(T k + n). -/
def L (k n : ℕ) : ℝ := lgIter k ((T k : ℝ) + (n : ℝ))

/-- f_m(n) = n * ∏_{k=1}^m L_k(n). -/
def f (m n : ℕ) : ℝ := (n : ℝ) * ∏ k ∈ Icc 1 m, L k n

/-- Truncated product without offsets: g_j(x) = x * ∏_{k=1}^j lg^(k) x. -/
def g (j : ℕ) (x : ℝ) : ℝ := x * ∏ k ∈ Icc 1 j, lgIter k x

/-! ### The tower -/

lemma lt_two_pow (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

lemma T_pos (k : ℕ) : 0 < T k := by
  induction k with
  | zero => simp [T]
  | succ k ih => show 0 < 2 ^ T k; positivity

lemma T_strictMono : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro k
  show T k < 2 ^ T k
  exact lt_two_pow _

lemma T_ge_two_pow (k : ℕ) : 2 ^ k ≤ T k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    show 2 ^ (k+1) ≤ 2 ^ T k
    exact Nat.pow_le_pow_right (by norm_num) (le_trans (Nat.succ_le_of_lt (lt_two_pow k)) ih)

lemma T_two_le {k : ℕ} (hk : 1 ≤ k) : 2 ≤ T k := by
  have h : T 1 ≤ T k := T_strictMono.monotone hk
  have e : T 1 = 2 := by simp [T]
  omega

lemma T_one_le_real (m : ℕ) : (1 : ℝ) ≤ T m := Nat.one_le_cast.mpr (T_pos m)

/-- lg (T (m+1)) = T m. -/
lemma logb_T (m : ℕ) : Real.logb 2 (T (m+1) : ℝ) = T m := by
  have h : ((T (m+1) : ℕ) : ℝ) = (2 : ℝ) ^ (T m) := by simp [T]
  rw [h, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]  -- ⚠ logb_pow form varies
  simp

/-- lg^(k) (T j) = T (j - k) for k ≤ j. -/
lemma lgIter_T (k : ℕ) : ∀ j, k ≤ j → lgIter k (T j : ℝ) = (T (j - k) : ℝ) := by
  induction k with
  | zero => intro j _; simp [lgIter]
  | succ k ih =>
    intro j hj
    have h1 := ih j (by omega)
    obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
    have h2 : j - (k+1) = m := by omega
    show Real.logb 2 (lgIter k (T j : ℝ)) = _
    rw [h1, hm, h2, logb_T]

/-! ### S1: monotonicity and lower bounds of iterated logs -/

/-- On [T k, ∞), for i ≤ k, lg^(i) is monotone and ≥ T (k - i). -/
theorem lgIter_mono_ge (i : ℕ) :
    ∀ {k : ℕ}, i ≤ k → ∀ {x y : ℝ}, (T k : ℝ) ≤ x → x ≤ y →
      lgIter i x ≤ lgIter i y ∧ (T (k - i) : ℝ) ≤ lgIter i x := by
  induction i with
  | zero =>
    intro k _ x y hx hxy
    exact ⟨by simpa [lgIter] using hxy, by simpa [lgIter] using hx⟩
  | succ i ih =>
    intro k hik x y hx hxy
    obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hik) hx hxy
    have hpos : (0 : ℝ) < T (k - i) := by exact_mod_cast T_pos _
    have hki : k - i = (k - (i + 1)) + 1 := by omega
    refine ⟨?_, ?_⟩
    · show Real.logb 2 (lgIter i x) ≤ Real.logb 2 (lgIter i y)
      exact Real.logb_le_logb_of_le (by norm_num) (lt_of_lt_of_le hpos h2) h1
    · show (T (k - (i + 1)) : ℝ) ≤ Real.logb 2 (lgIter i x)
      have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos h2
      rw [hki, logb_T] at h3
      exact h3

lemma one_le_lgIter {i k : ℕ} (hi : i ≤ k) {x : ℝ} (hx : (T k : ℝ) ≤ x) :
    1 ≤ lgIter i x :=
  le_trans (T_one_le_real _) (lgIter_mono_ge i hi hx le_rfl).2

/-- lg^(j+1) is monotone on [T j, ∞). -/
lemma lgIter_succ_mono {j : ℕ} {x y : ℝ} (hx : (T j : ℝ) ≤ x) (hxy : x ≤ y) :
    lgIter (j+1) x ≤ lgIter (j+1) y := by
  obtain ⟨h1, _⟩ := lgIter_mono_ge j le_rfl hx hxy
  have h0 : (0 : ℝ) < lgIter j x := lt_of_lt_of_le one_pos (one_le_lgIter le_rfl hx)
  show Real.logb 2 (lgIter j x) ≤ Real.logb 2 (lgIter j y)
  exact Real.logb_le_logb_of_le (by norm_num) h0 h1

lemma one_le_L (k n : ℕ) : 1 ≤ L k n := by
  unfold L
  exact one_le_lgIter le_rfl (by linarith [Nat.cast_nonneg (α := ℝ) n])

/-! ### Facts about g_j -/

lemma g_succ (j : ℕ) (x : ℝ) : g (j+1) x = g j x * lgIter (j+1) x := by
  unfold g
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1)]  -- ⚠ name may differ
  ring

lemma one_le_prodLg {j : ℕ} {x : ℝ} (hx : (T j : ℝ) ≤ x) :
    1 ≤ ∏ k ∈ Icc 1 j, lgIter k x := by
  have h := Finset.prod_le_prod (s := Icc 1 j) (f := fun _ => (1 : ℝ))
    (g := fun k => lgIter k x) (fun _ _ => zero_le_one)
    (fun k hk => one_le_lgIter (mem_Icc.1 hk).2 hx)
  simpa using h

lemma one_le_g {j : ℕ} {x : ℝ} (hx : (T j : ℝ) ≤ x) : 1 ≤ g j x := by
  have hx1 : (1 : ℝ) ≤ x := le_trans (T_one_le_real j) hx
  unfold g
  exact one_le_mul_of_one_le_of_one_le hx1 (one_le_prodLg hx)

lemma le_g {j : ℕ} {x : ℝ} (hx : (T j : ℝ) ≤ x) : x ≤ g j x := by
  have hx0 : 0 ≤ x := le_trans (by linarith [T_one_le_real j]) hx
  unfold g
  calc x = x * 1 := (mul_one x).symm
    _ ≤ x * ∏ k ∈ Icc 1 j, lgIter k x :=
        mul_le_mul_of_nonneg_left (one_le_prodLg hx) hx0

lemma g_mono {j : ℕ} {x y : ℝ} (hx : (T j : ℝ) ≤ x) (hxy : x ≤ y) : g j x ≤ g j y := by
  unfold g
  have hx0 : 0 ≤ x := le_trans (by linarith [T_one_le_real j]) hx
  have hnn : ∀ k ∈ Icc 1 j, 0 ≤ lgIter k x := fun k hk =>
    le_trans zero_le_one (one_le_lgIter (mem_Icc.1 hk).2 hx)
  have hP0 : 0 ≤ ∏ k ∈ Icc 1 j, lgIter k x := Finset.prod_nonneg hnn
  refine mul_le_mul hxy ?_ hP0 (le_trans hx0 hxy)
  refine Finset.prod_le_prod hnn ?_
  intro k hk
  exact (lgIter_mono_ge k (mem_Icc.1 hk).2 hx hxy).1

/-- For T j ≤ n:  g_j(n) ≤ f_j(n). -/
lemma g_le_f {j n : ℕ} (hn : T j ≤ n) : g j (n : ℝ) ≤ f j n := by
  have hnT : (T j : ℝ) ≤ n := by exact_mod_cast hn
  unfold g f
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
  refine Finset.prod_le_prod
    (fun k hk => le_trans zero_le_one (one_le_lgIter (mem_Icc.1 hk).2 hnT)) ?_
  intro k hk
  unfold L
  have hle : (n : ℝ) ≤ (T k : ℝ) + n := by linarith [Nat.cast_nonneg (α := ℝ) (T k)]
  exact (lgIter_mono_ge k (mem_Icc.1 hk).2 hnT hle).1

end TowerLog

end
