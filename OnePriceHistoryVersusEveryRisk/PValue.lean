/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Nulls
public import OnePriceHistoryVersusEveryRisk.WindowAverage

/-!
# The p-values

The Chernoff bound for the binomial tail, validity of the combined p-value, and its uniform guarantee
over stationary laws.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction
open Marker

noncomputable section

variable {d : ℝ} {n : ℕ}

/-- The Chernoff bound: if the down fraction `K / n` is at least `d`, the binomial tail is at most
`exp(-n D(K/n‖d))`. -/
lemma tailP_le_exp (h0 : 0 < d) (h1 : d < 1) (hn : 1 ≤ n) (x : Fin n → Bool)
    (hx : d ≤ (downCount x : ℝ) / n) :
    tailP d x ≤ Real.exp (-(n * klBin ((downCount x : ℝ) / n) d)) := by
  rcases Nat.eq_zero_or_pos (downCount x) with h | h
  · rw [h] at hx; simp at hx; linarith
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← ratio_fitted_eq_exp h0 h1 hn x h]
    refine tailP_le_ratio_aux h0 hx (div_le_one_of_le₀ (by exact_mod_cast downCount_le x) hn0.le) x
      fun hq => ?_
    have := (div_eq_one_iff_eq hn0.ne').1 hq
    exact_mod_cast this

/-- For `0 < d ≤ q < 1` the binomial tail is at most the likelihood ratio `B_{n,d}(x) / B_{n,q}(x)`. -/
lemma tailP_le_ratio (h0 : 0 < d) {q : ℝ} (hq : d ≤ q) (h1 : q < 1) (x : Fin n → Bool) :
    tailP d x ≤ iidMass d x / iidMass q x :=
  tailP_le_ratio_aux h0 hq h1.le x fun h => absurd h h1.ne

theorem isTypedPValue_comboP (h0 : 0 < d) (h1 : d < 1) (det : Bool) (Q : (Fin n → Bool) → ℝ)
    (hQ : ∀ x, 0 < Q x) (hQ1 : ∑ x, Q x = 1) :
    IsTypedPValue det (monotoneNull d n) (comboP det d Q) :=
  isTypedPValue_comboP_aux h0 h1 det Q hQ hQ1

/-- Estimate (12) of the written proof, for both types of p-value. It is a lower bound only, uniform over
stationary probability laws and over `Q`, and `eventually_power_ge` rests on it. -/
theorem window_average (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (ha : Tendsto a atTop (𝓝 α)) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hψ0 : ∀ u, 0 ≤ ψ u)
    (hsupp : det = true → ∃ δ : ℝ, 0 < δ ∧ ∀ u, u < δ ∨ 1 - δ < u → ψ u = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Q : (Fin n → Bool) → ℝ) (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ →
      MeasurePreserving shift μ μ →
      α * ∫ w, ψ (downFraction n w) ∂μ - ε ≤
        ∫ w, ψ (downFraction n w) * rejectProb (comboP det d Q) (a n) (firstMoves n w) ∂μ := by
  rcases hα0.eq_or_lt with rfl | hαpos
  · refine Eventually.of_forall fun n Q μ hμ _ => ?_
    have : 0 ≤ ∫ w, ψ (downFraction n w) * rejectProb (comboP det d Q) (a n) (firstMoves n w) ∂μ :=
      integral_nonneg fun w => mul_nonneg (hψ0 _) (rejectProb_nonneg _ _ _)
    linarith
  cases det
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hψ.continuousOn
    have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
    have hw : Tendsto wgt atTop (𝓝 0) := by
      unfold wgt
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have hlev : Tendsto (fun n => (1 - 2 * wgt n) * a n) atTop (𝓝 α) := by
      simpa using ((hw.const_mul 2).const_sub 1).mul ha
    have hκ : 0 < ε / (C + 1) := by positivity
    filter_upwards [hlev.eventually_const_le (show α - ε / (C + 1) < α by linarith),
      ha.eventually_const_le hαpos, ha.eventually_le_const hα1] with n hn ha0 ha1 Q μ hμ _
    have hψint : Integrable (fun w => ψ (downFraction n w)) μ :=
      integrable_prefixFun fun x : Fin n → Bool => ψ ((downCount x : ℝ) / n)
    have hI1 : ∫ w, ψ (downFraction n w) ∂μ ≤ C + 1 := by
      calc _ ≤ ∫ _w, (C + 1) ∂μ := integral_mono hψint (integrable_const _) fun w => by
            have := (le_abs_self _).trans
              (hC _ ⟨downFraction_nonneg n w, downFraction_le_one n w⟩)
            simp only
            linarith
        _ = _ := by simp
    calc α * ∫ w, ψ (downFraction n w) ∂μ - ε
        ≤ (α - ε / (C + 1)) * ∫ w, ψ (downFraction n w) ∂μ := by
          have : ε / (C + 1) * ∫ w, ψ (downFraction n w) ∂μ ≤ ε := by
            calc _ ≤ ε / (C + 1) * (C + 1) := by gcongr
              _ = ε := by field_simp
          linarith
      _ = ∫ w, ψ (downFraction n w) * (α - ε / (C + 1)) ∂μ := by
          rw [integral_mul_const, mul_comm]
      _ ≤ _ := by
          refine integral_mono (hψint.mul_const _)
            (integrable_prefixFun fun x : Fin n → Bool => ψ ((downCount x : ℝ) / n) *
              rejectProb (comboP false d Q) (a n) x) fun w => ?_
          exact mul_le_mul_of_nonneg_left
            (hn.trans (le_rejectProb_random d Q (firstMoves n w) ha0 ha1)) (hψ0 _)
  · exact window_average_det d hαpos hα1 ha ψ hψ hψ0 (hsupp rfl) hε


end

end OnePriceHistoryVersusEveryRisk
