/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.MarkerBound

/-!
# Growth of the marker length

The marker length is about `√log n`, so markers become long but almost every word of balanced down
fraction still contains one.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

/-- The error in the bound of `markerP` by the score. -/
def markerErr (δ : ℝ) (n : ℕ) : ℝ :=
  (gridSize n : ℝ) / markerLen n + (n + 1) * (1 - δ ^ markerLen n) ^ (n / markerLen n)

lemma tendsto_sqrt_log : Tendsto (fun n : ℕ => √(Real.log ((n : ℝ) + 1))) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))

lemma tendsto_markerLen : Tendsto markerLen atTop atTop := by
  have h := tendsto_nat_floor_atTop.comp tendsto_sqrt_log
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [eventually_ge_atTop b, h.eventually_ge_atTop b] with n h1 h2
  exact le_min h1 (h2.trans (Nat.le_add_left _ _))

lemma tendsto_gridSize : Tendsto gridSize atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [tendsto_markerLen.eventually_ge_atTop (b * b)] with n h
    exact Nat.le_sqrt.2 h

/-- For `0 < δ < 1` and all large `n`, the marker length `m` satisfies `4 m log(n + 1) ≤ n δ ^ m`, and
`log(n + 1) ≥ 1`. -/
lemma eventually_marker_growth {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    ∀ᶠ n : ℕ in atTop, 4 * (markerLen n : ℝ) * Real.log ((n : ℝ) + 1) ≤ n * δ ^ markerLen n ∧
      1 ≤ Real.log ((n : ℝ) + 1) := by
  set D : ℝ := -Real.log δ with hD
  have hDpos : 0 < D := neg_pos.2 (Real.log_neg h0 h1)
  have h40 : ∀ᶠ s : ℝ in atTop, 40 * s ^ 3 ≤ Real.exp s := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).const_mul 40
    rw [mul_zero] at h
    filter_upwards [h.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with s hs
    rw [Real.exp_neg] at hs
    have := Real.exp_pos s
    calc 40 * s ^ 3 = 40 * (s ^ 3 * (Real.exp s)⁻¹) * Real.exp s := by field_simp
      _ ≤ 1 * Real.exp s := by gcongr
      _ = _ := one_mul _
  filter_upwards [tendsto_sqrt_log.eventually h40,
    tendsto_sqrt_log.eventually_ge_atTop (5 * D + 1), eventually_ge_atTop 1] with n hs1 hs2 hn
  set s : ℝ := √(Real.log ((n : ℝ) + 1)) with hs
  have hs0 : 1 ≤ s := by linarith
  have hlog0 : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hsq : s ^ 2 = Real.log ((n : ℝ) + 1) := Real.sq_sqrt hlog0
  have hn1 : (n : ℝ) + 1 = Real.exp (s ^ 2) := by rw [hsq, Real.exp_log (by positivity)]
  have hm : (markerLen n : ℝ) ≤ 4 + s := by
    calc (markerLen n : ℝ) ≤ ((4 + ⌊s⌋₊ : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ 4 + s := by push_cast; linarith [Nat.floor_le (show 0 ≤ s by linarith)]
  have hδm : Real.exp (-(D * (4 + s))) ≤ δ ^ markerLen n := by
    rw [← Real.exp_log h0, ← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    have : D * markerLen n ≤ D * (4 + s) := mul_le_mul_of_nonneg_left hm hDpos.le
    rw [hD] at this ⊢
    linarith
  refine ⟨?_, by rw [← hsq]; nlinarith⟩
  rw [← hsq]
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 : s ≤ s ^ 2 - D * (4 + s) := by nlinarith
  have e2 : Real.exp s ≤ (n + 1) * δ ^ markerLen n := by
    calc Real.exp s ≤ Real.exp (s ^ 2 - D * (4 + s)) := Real.exp_le_exp.2 e1
      _ = (n + 1) * Real.exp (-(D * (4 + s))) := by rw [sub_eq_add_neg, Real.exp_add, hn1]
      _ ≤ _ := by gcongr
  have e3 : ((n : ℝ) + 1) * δ ^ markerLen n ≤ 2 * (n * δ ^ markerLen n) := by
    have : 0 < δ ^ markerLen n := pow_pos h0 _
    nlinarith
  have e4 : 4 * (markerLen n : ℝ) * s ^ 2 ≤ 4 * (4 + s) * s ^ 2 := by gcongr
  have e5 : 4 * (4 + s) * s ^ 2 ≤ 20 * s ^ 3 := by nlinarith [sq_nonneg s]
  linarith

lemma eventually_two_mul_markerLen_le : ∀ᶠ n : ℕ in atTop, 2 * markerLen n ≤ n := by
  filter_upwards [eventually_marker_growth (δ := 1 / 2) (by norm_num) (by norm_num)] with n hn
  have h1 : ((1 : ℝ) / 2) ^ markerLen n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (n : ℝ) * (1 / 2) ^ markerLen n ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) h1
  have h3 : (0 : ℝ) ≤ markerLen n := Nat.cast_nonneg _
  have h4 : 2 * (markerLen n : ℝ) ≤ n := by nlinarith [hn.1, hn.2]
  exact_mod_cast h4

lemma tendsto_gridSize_div : Tendsto (fun n => (gridSize n : ℝ) / markerLen n) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_gridSize))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h1 : (0 : ℝ) < markerLen n := by exact_mod_cast markerLen_pos hn
  have h2 : (0 : ℝ) < gridSize n := by exact_mod_cast gridSize_pos hn
  have h3 : (gridSize n : ℝ) * gridSize n ≤ markerLen n := by exact_mod_cast gridSize_mul_self_le n
  simp only [Function.comp_apply]
  rw [div_le_iff₀ h1, inv_mul_eq_div, le_div_iff₀ h2]
  exact h3

/-- The error in `markerP_le` tends to zero for every `δ` in `(0,1)`. -/
lemma tendsto_markerErr {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) :
    Tendsto (markerErr δ) atTop (𝓝 0) := by
  have hz : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * (1 - δ ^ markerLen n) ^ (n / markerLen n)) atTop
      (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    · have : δ ^ markerLen n ≤ 1 := pow_le_one₀ h0.le h1.le
      have : 0 ≤ 1 - δ ^ markerLen n := by linarith
      positivity
    · filter_upwards [eventually_marker_growth h0 h1, eventually_ge_atTop 1,
        eventually_two_mul_markerLen_le] with n hn hn1 h2m
      set m := markerLen n
      have hm : 0 < m := markerLen_pos hn1
      have hmr : (0 : ℝ) < m := by exact_mod_cast hm
      set x := δ ^ m
      have hx : x ≤ 1 := pow_le_one₀ h0.le h1.le
      have hx0 : 0 < x := pow_pos h0 _
      have ht : (n : ℝ) ≤ 2 * m * (n / m : ℕ) := by
        have h3 := Nat.lt_div_mul_add (a := n) hm
        have h4 : 1 ≤ n / m := (Nat.one_le_div_iff hm).2 (by omega)
        have : n ≤ 2 * m * (n / m) := by nlinarith
        exact_mod_cast this
      have h5 : 2 * Real.log ((n : ℝ) + 1) ≤ (n / m : ℕ) * x := by
        have : 2 * m * (2 * Real.log ((n : ℝ) + 1)) ≤ 2 * m * ((n / m : ℕ) * x) := by
          calc _ = 4 * m * Real.log ((n : ℝ) + 1) := by ring
            _ ≤ n * x := hn.1
            _ ≤ 2 * m * (n / m : ℕ) * x := by gcongr
            _ = _ := by ring
        exact le_of_mul_le_mul_left this (by positivity)
      have h6 : (1 - x) ^ (n / m) ≤ Real.exp (-(2 * Real.log ((n : ℝ) + 1))) := by
        calc (1 - x) ^ (n / m) ≤ Real.exp (-x) ^ (n / m) := by
              refine pow_le_pow_left₀ (by linarith) ?_ _
              linarith [Real.add_one_le_exp (-x)]
          _ = Real.exp (-((n / m : ℕ) * x)) := by rw [← Real.exp_nat_mul]; ring_nf
          _ ≤ _ := Real.exp_le_exp.2 (by linarith)
      have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have h7 : Real.exp (-(2 * Real.log ((n : ℝ) + 1))) = 1 / ((n : ℝ) + 1) ^ 2 := by
        rw [Real.exp_neg, two_mul, Real.exp_add, Real.exp_log hp, sq, one_div]
      calc ((n : ℝ) + 1) * (1 - x) ^ (n / m) ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
            rw [← h7]; gcongr
        _ = 1 / ((n : ℝ) + 1) := by field_simp
  have h := tendsto_gridSize_div.add hz
  rw [add_zero] at h
  exact h

end Marker

end

end OnePriceHistoryVersusEveryRisk
