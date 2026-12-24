/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Truncation
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Binomial masses at the fitted parameter

Stirling estimates for the binomial mass `b_{n,k}(k/n)`, and the lower binomial tail relative to its
last term.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

open Stirling

/-- The binomial mass `b_{n,k}(k/n)` at its fitted parameter. -/
def modeMass (n k : ℕ) : ℝ :=
  (n.choose k : ℝ) * ((k : ℝ) / n) ^ k * (1 - (k : ℝ) / n) ^ (n - k)

lemma stirlingSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirlingSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact stirlingSeq'_pos m

lemma stirlingSeq_le {n : ℕ} (hn : 1 ≤ n) : stirlingSeq n ≤ Real.exp 1 / √2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [← stirlingSeq_one]
  exact stirlingSeq'_antitone (Nat.zero_le m)

lemma factorial_eq_stirlingSeq {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) = stirlingSeq n * (√(2 * n) * (n / Real.exp 1) ^ n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [stirlingSeq, div_mul_cancel₀]
  positivity

/-- The reciprocal of the binomial mass at its fitted parameter, exactly, through the Stirling
quotients `s_n = n! / (√(2n) (n/e)^n)`: for `1 ≤ k < n` it equals
`√n √2 (s_k s_{n-k} / s_n) √((k/n)(1 - k/n))`. -/
lemma inv_modeMass {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (modeMass n k)⁻¹ = √n * (√2 * (stirlingSeq k * stirlingSeq (n - k) / stirlingSeq n) *
      √((k : ℝ) / n * (1 - (k : ℝ) / n))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  have hj : 1 ≤ j := by omega
  have hsub : k + j - k = j := by omega
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hkj : 1 ≤ k + j := by omega
  have hc := Nat.choose_mul_factorial_mul_factorial hkn.le
  rw [hsub] at hc
  have hc' : ((k + j).choose k : ℝ) * (k.factorial * j.factorial) = (k + j).factorial := by
    rw [← mul_assoc]; exact_mod_cast hc
  rw [factorial_eq_stirlingSeq hk, factorial_eq_stirlingSeq hj, factorial_eq_stirlingSeq hkj] at hc'
  have sk := stirlingSeq_pos hk
  have sj := stirlingSeq_pos hj
  have sn := stirlingSeq_pos hkj
  have h1 : 1 - (k : ℝ) / (k + j : ℕ) = j / (k + j : ℕ) := by push_cast; field_simp; ring
  rw [modeMass, hsub, h1]
  rw [show (k : ℝ) / ((k + j : ℕ) : ℝ) * (j / ((k + j : ℕ) : ℝ)) =
    (k * j) / ((k + j : ℕ) : ℝ) ^ 2 by field_simp]
  rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_mul hk'.le]
  have hN : (0 : ℝ) < ((k + j : ℕ) : ℝ) := by exact_mod_cast hkj
  rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two] at hc'
  generalize hNe : ((k + j : ℕ) : ℝ) = N at hc' hN ⊢
  have s2 : 0 < √(2 : ℝ) := by positivity
  have s2' : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hNs : √N * √N = N := Real.mul_self_sqrt hN.le
  have hsN : 0 < √N := Real.sqrt_pos.2 hN
  have hsk : 0 < √(k : ℝ) := Real.sqrt_pos.2 hk'
  have hsj : 0 < √(j : ℝ) := Real.sqrt_pos.2 hj'
  have he := Real.exp_pos 1
  rw [div_pow, div_pow, div_pow] at hc'
  rw [div_pow, div_pow]
  have hch : ((k + j).choose k : ℝ) = stirlingSeq (k + j) * √N * N ^ (k + j) /
      (stirlingSeq k * stirlingSeq j * √2 * √k * √j * k ^ k * j ^ j) := by
    rw [eq_div_iff (by positivity)]
    have h2 : (Real.exp 1) ^ (k + j) = Real.exp 1 ^ k * Real.exp 1 ^ j := pow_add _ _ _
    rw [h2] at hc'
    field_simp at hc'
    linear_combination hc'
  rw [hch, pow_add]
  rw [inv_eq_iff_eq_inv]
  field_simp
  linear_combination hNs

lemma modeMass_zero (n : ℕ) : modeMass n 0 = 1 := by simp [modeMass]

lemma modeMass_self {n : ℕ} (hn : 1 ≤ n) : modeMass n n = 1 := by
  have : (n : ℝ) ≠ 0 := by positivity
  simp [modeMass, this]

lemma modeMass_pos {n k : ℕ} (hkn : k ≤ n) : 0 < modeMass n k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [modeMass_zero]; exact one_pos
  rcases hkn.eq_or_lt with rfl | hkn'
  · rw [modeMass_self hk]; exact one_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast hk.trans hkn'
  have h1 : (k : ℝ) / n < 1 := by rw [div_lt_one hn]; exact_mod_cast hkn'
  have h2 : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hkn
  have h3 : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : 0 < 1 - (k : ℝ) / n := by linarith
  unfold modeMass; positivity

/-- Stirling with bounded multiplicative errors: for all `1 ≤ k < n` the reciprocal binomial mass at
its fitted parameter is at most `(e²/√(2π)) √n √((k/n)(1 - k/n))`. -/
lemma inv_modeMass_le {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    (modeMass n k)⁻¹ ≤ √n * (Real.exp 1 ^ 2 / (√2 * √Real.pi) *
      √((k : ℝ) / n * (1 - (k : ℝ) / n))) := by
  rw [inv_modeMass hk hkn]
  have sk := stirlingSeq_pos hk
  have sj := stirlingSeq_pos (n := n - k) (by omega)
  have hp : 0 < √Real.pi := Real.sqrt_pos.2 Real.pi_pos
  have h : √2 * (stirlingSeq k * stirlingSeq (n - k) / stirlingSeq n) ≤
      √2 * (Real.exp 1 / √2 * (Real.exp 1 / √2) / √Real.pi) := by
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg 2)
    exact div_le_div₀ (by positivity) (mul_le_mul (stirlingSeq_le hk) (stirlingSeq_le (by omega))
      sj.le (by positivity)) hp (sqrt_pi_le_stirlingSeq (by omega))
  have h2 : √2 * (Real.exp 1 / √2 * (Real.exp 1 / √2) / √Real.pi) =
      Real.exp 1 ^ 2 / (√2 * √Real.pi) := by
    field_simp
  rw [h2] at h
  gcongr

/-- If `k/n → u` with `0 < u < 1`, then `1/(√n b_{n,k}(k/n)) → √(2π u(1-u))`. -/
lemma tendsto_inv_modeMass {n k : ℕ → ℕ} {u : ℝ} (hn : Tendsto n atTop atTop)
    (hu : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 u)) (hu0 : 0 < u) (hu1 : u < 1) :
    Tendsto (fun j => (modeMass (n j) (k j))⁻¹ / √(n j)) atTop
      (𝓝 √(2 * Real.pi * u * (1 - u))) := by
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hkR : Tendsto (fun j => (k j : ℝ)) atTop atTop := by
    refine (hu.pos_mul_atTop hu0 hnR).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have : (0 : ℝ) < n j := by exact_mod_cast hj
    field_simp
  have hk : Tendsto k atTop atTop := tendsto_natCast_atTop_iff.1 hkR
  have hlt : ∀ᶠ j in atTop, k j < n j := by
    filter_upwards [hu.eventually (gt_mem_nhds hu1), hn.eventually_ge_atTop 1] with j hj h1
    have : (0 : ℝ) < n j := by exact_mod_cast h1
    rw [div_lt_one this] at hj
    exact_mod_cast hj
  have hmR : Tendsto (fun j => ((n j - k j : ℕ) : ℝ)) atTop atTop := by
    refine ((tendsto_const_nhds.sub hu).pos_mul_atTop (sub_pos.2 hu1) hnR).congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1, hlt] with j hj h1
    have : (0 : ℝ) < n j := by exact_mod_cast hj
    rw [Nat.cast_sub h1.le]
    field_simp
  have hm : Tendsto (fun j => n j - k j) atTop atTop := tendsto_natCast_atTop_iff.1 hmR
  have hp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hS := tendsto_stirlingSeq_sqrt_pi
  have h1 : Tendsto (fun j => √2 * (stirlingSeq (k j) * stirlingSeq (n j - k j) / stirlingSeq (n j)) *
      √((k j : ℝ) / n j * (1 - (k j : ℝ) / n j))) atTop
      (𝓝 (√2 * (√Real.pi * √Real.pi / √Real.pi) * √(u * (1 - u)))) :=
    (tendsto_const_nhds.mul (((hS.comp hk).mul (hS.comp hm)).div (hS.comp hn) hp)).mul
      (hu.mul (tendsto_const_nhds.sub hu)).sqrt
  have h2 : √2 * (√Real.pi * √Real.pi / √Real.pi) * √(u * (1 - u)) =
      √(2 * Real.pi * u * (1 - u)) := by
    rw [mul_div_assoc, div_self hp, mul_one, ← Real.sqrt_mul zero_le_two,
      ← Real.sqrt_mul (by positivity), mul_assoc (2 * Real.pi)]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [hk.eventually_ge_atTop 1, hlt, hn.eventually_ge_atTop 1] with j hj h1 h3
  have : (0 : ℝ) < √(n j : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast h3)
  rw [inv_modeMass hj h1, mul_div_cancel_left₀ _ this.ne']

/-! ### The lower tail relative to its last term -/

/-- The product of the first `i` backward ratios from count `k`. For `i ≤ k` it equals
`b_{n,k-i}(d) / b_{n,k}(d)`, and for `i > k` it is zero. -/
def backRatio (d : ℝ) (n k i : ℕ) : ℝ :=
  ∏ l ∈ Finset.range i, (((k - l : ℕ) : ℝ) * (1 - d)) / ((((n - k : ℕ) : ℝ) + l + 1) * d)

/-- The sum `S_{n,k} = F_n(k) / b_{n,k}(d)`. -/
def tailSum (d : ℝ) (n k : ℕ) : ℝ := ∑ i ∈ Finset.range (k + 1), backRatio d n k i

variable {d : ℝ}

lemma backRatio_nonneg (h0 : 0 < d) (h1 : d < 1) (n k i : ℕ) : 0 ≤ backRatio d n k i := by
  have : 0 < 1 - d := by linarith
  exact Finset.prod_nonneg fun l _ => by positivity

lemma backRatio_eq_zero (n : ℕ) {k i : ℕ} (hi : k < i) : backRatio d n k i = 0 :=
  Finset.prod_eq_zero (Finset.mem_range.2 hi) (by simp)

lemma choose_sub_eq (h0 : 0 < d) {n k : ℕ} (hkn : k ≤ n) {i : ℕ} (hi : i ≤ k) :
    (n.choose (k - i) : ℝ) * d ^ (k - i) * (1 - d) ^ (n - (k - i)) =
      (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k) * backRatio d n k i := by
  induction i with
  | zero => simp [backRatio]
  | succ i ih =>
    rw [backRatio, Finset.prod_range_succ, ← backRatio, ← mul_assoc, ← ih (by omega)]
    obtain ⟨m, hm⟩ : ∃ m, k - i = m + 1 := ⟨k - i - 1, by omega⟩
    have hm2 : k - (i + 1) = m := by omega
    have hm3 : n - m = n - (m + 1) + 1 := by omega
    have h := Nat.choose_succ_right_eq n m
    have h' : (n.choose (m + 1) : ℝ) * (m + 1) = n.choose m * (((n - k : ℕ) : ℝ) + i + 1) := by
      have h2 : ((n - m : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) + i + 1 := by
        rw [show n - m = (n - k) + i + 1 by omega]; push_cast; ring
      rw [← h2]; exact_mod_cast h
    rw [hm2, hm, hm3, pow_succ, pow_succ]
    have hpos : ((n - k : ℕ) : ℝ) + i + 1 ≠ 0 := by positivity
    push_cast
    field_simp
    linear_combination (d - 1) * (1 - d) ^ (n - (m + 1)) * h'

lemma lowerTail_eq_mul_tailSum (h0 : 0 < d) {n k : ℕ} (hkn : k ≤ n) :
    lowerTail d n k = (n.choose k : ℝ) * d ^ k * (1 - d) ^ (n - k) * tailSum d n k := by
  rw [lowerTail, tailSum, Finset.mul_sum, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← choose_sub_eq h0 hkn hi']
  simp only [show k + 1 - 1 - i = k - i by omega]

lemma one_le_tailSum (h0 : 0 < d) (h1 : d < 1) (n k : ℕ) : 1 ≤ tailSum d n k := by
  have h := Finset.single_le_sum (f := backRatio d n k) (s := Finset.range (k + 1))
    (fun i _ => backRatio_nonneg h0 h1 n k i) (Finset.mem_range.2 (Nat.succ_pos k))
  rwa [show backRatio d n k 0 = 1 by simp [backRatio]] at h

/-- Finite sums of backward ratios are at most the full sum. -/
lemma sum_backRatio_le (h0 : 0 < d) (h1 : d < 1) (n k J : ℕ) :
    ∑ i ∈ Finset.range J, backRatio d n k i ≤ tailSum d n k := by
  rw [tailSum]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left J (k + 1)))
    fun i _ _ => backRatio_nonneg h0 h1 n k i).trans (le_of_eq ?_)
  refine (Finset.sum_subset (Finset.range_mono (le_max_right J (k + 1))) fun i _ hi => ?_).symm
  exact backRatio_eq_zero n (by simpa using hi)

lemma tailSum_eq_tsum (n k : ℕ) : tailSum d n k = ∑' i, backRatio d n k i := by
  rw [tailSum, tsum_eq_sum]
  intro i hi
  exact backRatio_eq_zero n (by simpa using hi)

/-- Along `k/n → u` with `u < 1`, each backward ratio product tends to a power of
`r(u) = u(1-d)/((1-u)d)`. -/
lemma tendsto_backRatio (h0 : 0 < d) {n k : ℕ → ℕ} {u : ℝ} (hn : Tendsto n atTop atTop)
    (hkn : ∀ j, k j ≤ n j) (hu : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 u)) (hu1 : u < 1)
    (i : ℕ) :
    Tendsto (fun j => backRatio d (n j) (k j) i) atTop (𝓝 ((u * (1 - d) / ((1 - u) * d)) ^ i)) := by
  rw [← Finset.card_range i, ← Finset.prod_const, Finset.card_range]
  refine tendsto_finsetProd _ fun l _ => ?_
  have hnR : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have hz : ∀ c : ℝ, Tendsto (fun j => c / (n j : ℝ)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop hnR
  -- the numerator divided by `n`
  have h1 : Tendsto (fun j => ((k j - l : ℕ) : ℝ) / n j) atTop (𝓝 u) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun j => (k j : ℝ) / n j - l / n j)
      (by simpa using hu.sub (hz l)) hu (fun j => ?_) (fun j => ?_)
    · dsimp only
      rw [← sub_div]
      have : (k j : ℝ) - l ≤ ((k j - l : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add]; exact_mod_cast (by omega : k j ≤ (k j - l) + l)
      gcongr
    · dsimp only
      gcongr
      exact Nat.sub_le _ _
  have h2 : Tendsto (fun j => (((n j - k j : ℕ) : ℝ) + l + 1) / n j) atTop (𝓝 (1 - u)) := by
    have := (tendsto_const_nhds (x := (1 : ℝ))).sub hu |>.add (hz (l + 1))
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1] with j hj
    have : (0 : ℝ) < n j := by exact_mod_cast hj
    rw [Nat.cast_sub (hkn j)]
    field_simp
    ring
  have h3 := (h1.mul_const (1 - d)).div (h2.mul_const d)
    (mul_ne_zero (sub_pos.2 hu1).ne' h0.ne')
  refine h3.congr' ?_
  filter_upwards [hn.eventually_ge_atTop 1] with j hj
  have : (0 : ℝ) < n j := by exact_mod_cast hj
  have h4 : ((n j - k j : ℕ) : ℝ) + l + 1 ≠ 0 := by positivity
  simp only [Pi.div_apply]
  field_simp

/-- For `k ≤ n` and `k < n`, the product of `i` backward ratios is at most the `i`-th power of
`k(1-d)/((n-k)d)`. -/
lemma backRatio_le (h0 : 0 < d) (h1 : d < 1) {n k : ℕ} (hkn : k < n) (i : ℕ) :
    backRatio d n k i ≤ ((k : ℝ) * (1 - d) / (((n - k : ℕ) : ℝ) * d)) ^ i := by
  have hd : 0 < 1 - d := by linarith
  have hnk : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hkn
  rw [← Finset.card_range i, ← Finset.prod_const, Finset.card_range]
  refine Finset.prod_le_prod₀ (fun l _ => by positivity) fun l _ => ?_
  have : ((k - l : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le _ _
  gcongr
  have : (0 : ℝ) ≤ l := by positivity
  linarith

/-- Along `k/n → u` with `0 ≤ u < d`, geometric domination gives `S_{n,k} → 1/(1 - r(u))`. -/
lemma tendsto_tailSum (h0 : 0 < d) (h1 : d < 1) {n k : ℕ → ℕ} {u : ℝ} (hn : Tendsto n atTop atTop)
    (hkn : ∀ j, k j ≤ n j) (hu : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 u)) (hu0 : 0 ≤ u)
    (hud : u < d) :
    Tendsto (fun j => tailSum d (n j) (k j)) atTop
      (𝓝 (1 - u * (1 - d) / ((1 - u) * d))⁻¹) := by
  have hd : 0 < 1 - d := by linarith
  have hu1 : 0 < 1 - u := by linarith
  set r := u * (1 - d) / ((1 - u) * d) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by rw [hr, div_lt_one (by positivity)]; nlinarith
  obtain ⟨s, hrs, hs1⟩ := exists_between hr1
  have hs0 : 0 ≤ s := hr0.trans hrs.le
  simp_rw [tailSum_eq_tsum]
  rw [← tsum_geometric_of_lt_one hr0 hr1]
  refine tendsto_tsum_of_dominated_convergence (bound := fun i => s ^ i)
    (summable_geometric_of_lt_one hs0 hs1)
    (tendsto_backRatio h0 hn hkn hu (by linarith)) ?_
  -- the crude ratio converges to `r`
  have h3 : Tendsto (fun j => ((k j : ℝ) * (1 - d)) / (((n j - k j : ℕ) : ℝ) * d)) atTop (𝓝 r) := by
    have h4 := (hu.mul_const (1 - d)).div (((tendsto_const_nhds (x := (1 : ℝ))).sub hu).mul_const d)
      (mul_ne_zero hu1.ne' h0.ne')
    refine h4.congr' ?_
    filter_upwards [hn.eventually_ge_atTop 1, hu.eventually (gt_mem_nhds (hud.trans h1))]
      with j hj h5
    have hnj : (0 : ℝ) < n j := by exact_mod_cast hj
    rw [div_lt_one hnj] at h5
    have h6 : (0 : ℝ) < n j - k j := by linarith
    simp only [Pi.div_apply]
    rw [Nat.cast_sub (hkn j)]
    have h7 : 1 - (k j : ℝ) / n j = (n j - k j) / n j := by field_simp
    rw [h7]
    field_simp
  filter_upwards [hn.eventually_ge_atTop 1, hu.eventually (gt_mem_nhds (hud.trans h1)),
    h3.eventually (gt_mem_nhds hrs)] with j hj h5 h6 i
  have hnj : (0 : ℝ) < n j := by exact_mod_cast hj
  rw [div_lt_one hnj] at h5
  have h7 : k j < n j := by exact_mod_cast h5
  rw [Real.norm_of_nonneg (backRatio_nonneg h0 h1 _ _ _)]
  refine (backRatio_le h0 h1 h7 i).trans (pow_le_pow_left₀ (by positivity) h6.le i)

/-- Along `k/n → d` the sums `S_{n,k}` tend to infinity. -/
lemma tendsto_tailSum_atTop (h0 : 0 < d) (h1 : d < 1) {n k : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hkn : ∀ j, k j ≤ n j) (hu : Tendsto (fun j => (k j : ℝ) / n j) atTop (𝓝 d)) :
    Tendsto (fun j => tailSum d (n j) (k j)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨J, hJ⟩ := exists_nat_gt b
  have hd : 0 < 1 - d := by linarith
  have hr : d * (1 - d) / ((1 - d) * d) = 1 := by field_simp
  have h2 : Tendsto (fun j => ∑ i ∈ Finset.range J, backRatio d (n j) (k j) i) atTop (𝓝 J) := by
    have := tendsto_finsetSum (Finset.range J) fun i _ => tendsto_backRatio h0 hn hkn hu h1 i
    simpa [hr] using this
  filter_upwards [h2.eventually (lt_mem_nhds hJ)] with j hj
  exact hj.le.trans (sum_backRatio_le h0 h1 _ _ J)

end

end OnePriceHistoryVersusEveryRisk
