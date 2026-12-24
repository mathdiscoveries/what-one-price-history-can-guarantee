/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Combined
public import OnePriceHistoryVersusEveryRisk.MarkerLimits
public import OnePriceHistoryVersusEveryRisk.WindowScan

/-!
# Averaging over neighbouring windows

Let the levels tend to `0 < α < 1`, and let `ψ` be a nonnegative continuous function that vanishes near `0`
and `1`. Under stationary probability laws, the expectation of `ψ(U_n)` on the event that the
deterministic combined p-value rejects is at least `α E[ψ(U_n)] - o(1)`, uniformly over these laws.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

namespace Marker

variable {μ : Measure (ℕ → Bool)} {n : ℕ}

lemma integrable_prefixFun [IsProbabilityMeasure μ] (f : (Fin n → Bool) → ℝ) :
    Integrable (fun w => f (firstMoves n w)) μ := by
  refine Integrable.of_bound (C := ∑ x, |f x|)
    ((measurable_of_finite f).comp (measurable_firstMoves n)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (Finset.mem_univ _)

lemma integral_window [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (i : ℕ)
    (f : (Fin n → Bool) → ℝ) : ∫ w, f (window n i w) ∂μ = ∫ w, f (firstMoves n w) ∂μ := by
  have h := (hs.iterate i)
  calc _ = ∫ w, f (firstMoves n w) ∂(μ.map shift^[i]) :=
        (integral_map h.measurable.aemeasurable
          ((measurable_of_finite f).comp (measurable_firstMoves n)).aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

lemma integrable_window [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (i : ℕ)
    (f : (Fin n → Bool) → ℝ) : Integrable (fun w => f (window n i w)) μ :=
  (hs.iterate i).integrable_comp_of_integrable (integrable_prefixFun f)

/-- The averaging step at one fixed horizon, from which `window_average_det` follows. There `R` is the
rejection indicator of the deterministic p-value, and `b / L` is a grid value slightly below `α`. -/
lemma window_average_step [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (hn : 1 ≤ n)
    (hm : 2 * markerLen n ≤ n + 1) {ψ : ℝ → ℝ} {C η : ℝ} (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hψ0 : ∀ u, 0 ≤ ψ u) (hψC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ u ≤ C)
    (hψη : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ v ∈ Set.Icc (0 : ℝ) 1, |u - v| ≤ (gridSize n : ℝ) / n →
      |ψ u - ψ v| ≤ η) {R : (Fin n → Bool) → ℝ} (hR0 : ∀ x, 0 ≤ R x)
    {b : ℕ} (hb : b ≤ gridSize n)
    (hR : ∀ w, ψ (downFraction n w) ≠ 0 → ∀ i < gridSize n,
      markerScore (window n i w) ≤ (b : ℝ) / gridSize n → R (window n i w) = 1) :
    (b : ℝ) / gridSize n * ∫ w, ψ (downFraction n w) ∂μ - η -
        C * (2 * ((gridSize n : ℝ) / markerLen n)) ≤
      ∫ w, ψ (downFraction n w) * R (firstMoves n w) ∂μ := by
  classical
  set L := gridSize n with hL
  have hL1 : 1 ≤ L := gridSize_pos hn
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ w, downFraction n w ∈ Set.Icc (0 : ℝ) 1 := fun w =>
    ⟨downFraction_nonneg n w, downFraction_le_one n w⟩
  set g : (Fin n → Bool) → ℝ := fun x => ψ ((downCount x : ℝ) / n) * R x with hg
  have hpt : ∀ w, b * ψ (downFraction n w) - L * η - L * C * (badScan n).indicator (fun _ => 1) w ≤
      ∑ i ∈ Finset.range L, g (window n i w) := by
    intro w
    have hgn : ∀ i, 0 ≤ g (window n i w) := fun i => mul_nonneg (hψ0 _) (hR0 _)
    have hsum0 : 0 ≤ ∑ i ∈ Finset.range L, g (window n i w) := Finset.sum_nonneg fun i _ => hgn i
    have hbr : (b : ℝ) ≤ L := by exact_mod_cast hb
    have hψw := hψ0 (downFraction n w)
    by_cases hw : w ∈ badScan n
    · rw [Set.indicator_of_mem hw]
      have h1 := hψC _ (hmem w)
      have : (b : ℝ) * ψ (downFraction n w) ≤ L * C := mul_le_mul hbr h1 hψw hLr.le
      have : 0 ≤ (L : ℝ) * η := by positivity
      linarith
    · rw [Set.indicator_of_notMem hw, mul_zero, sub_zero]
      by_cases hz : ψ (downFraction n w) = 0
      · have : 0 ≤ (L : ℝ) * η := by positivity
        rw [hz]; linarith
      set F := (Finset.range L).filter fun i => markerScore (window n i w) ≤ (b : ℝ) / L
      have hF : b ≤ F.card := card_score_le hn hm hw hb
      have hF' : F.card ≤ L := (Finset.card_filter_le _ _).trans_eq (Finset.card_range L)
      calc b * ψ (downFraction n w) - L * η ≤ F.card * (ψ (downFraction n w) - η) := by
            have h1 : (b : ℝ) ≤ F.card := by exact_mod_cast hF
            have h2 : (F.card : ℝ) ≤ L := by exact_mod_cast hF'
            nlinarith
        _ = ∑ i ∈ F, (ψ (downFraction n w) - η) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ F, g (window n i w) := Finset.sum_le_sum fun i hi => by
            obtain ⟨hiL, hiS⟩ := Finset.mem_filter.1 hi
            have hiL := Finset.mem_range.1 hiL
            have h3 : |downFraction n (shift^[i] w) - downFraction n w| ≤ (L : ℝ) / n :=
              (abs_downFraction_shift_sub_le n i w).trans (by gcongr)
            have h4 := (abs_le.1 (hψη _ (hmem _) _ (hmem w) h3)).1
            have h5 : g (window n i w) = ψ (downFraction n (shift^[i] w)) := by
              simp only [hg]
              rw [hR w hz i hiL hiS, mul_one]
              rfl
            rw [h5]; linarith
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => hgn i
  have hψint : Integrable (fun w => ψ (downFraction n w)) μ :=
    integrable_prefixFun fun x : Fin n → Bool => ψ ((downCount x : ℝ) / n)
  have hbint : Integrable ((badScan n).indicator fun _ => (1 : ℝ)) μ :=
    (integrable_const _).indicator (measurableSet_badScan n)
  have hint := integral_mono (μ := μ)
    (((hψint.const_mul (b : ℝ)).sub (integrable_const (L * η))).sub (hbint.const_mul (L * C)))
    (integrable_finsetSum _ fun i _ => integrable_window hs i g) hpt
  rw [integral_finsetSum _ fun i _ => integrable_window hs i g] at hint
  simp_rw [integral_window hs _ g] at hint
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hint
  have hl : ∫ w, (b * ψ (downFraction n w) - L * η - L * C * (badScan n).indicator (fun _ => 1) w) ∂μ
      = b * ∫ w, ψ (downFraction n w) ∂μ - L * η - L * C * μ.real (badScan n) := by
    have i1 : Integrable (fun w => b * ψ (downFraction n w) - L * η) μ :=
      (hψint.const_mul _).sub (integrable_const _)
    rw [integral_sub i1 (hbint.const_mul _),
      integral_sub (hψint.const_mul _) (integrable_const _), integral_const_mul (b : ℝ),
      integral_const_mul (L * C), integral_indicator_const _ (measurableSet_badScan n)]
    simp
  have hint' : b * ∫ w, ψ (downFraction n w) ∂μ - L * η - L * C * μ.real (badScan n) ≤
      L * ∫ w, g (firstMoves n w) ∂μ := hl ▸ hint
  have hbad := mul_le_mul_of_nonneg_left (measureReal_badScan_le (n := n) hs hn)
    (mul_nonneg hLr.le hC)
  refine le_of_mul_le_mul_left ?_ hLr
  calc _ = b * ∫ w, ψ (downFraction n w) ∂μ - L * η - L * C * (2 * ((L : ℝ) / markerLen n)) := by
        field_simp
    _ ≤ b * ∫ w, ψ (downFraction n w) ∂μ - L * η - L * C * μ.real (badScan n) := by
        rw [← hL] at hbad; linarith
    _ ≤ _ := hint'

/-- The step (12) for deterministic tests with a positive limiting level. -/
lemma window_average_det (d : ℝ) {a : ℕ → ℝ} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ha : Tendsto a atTop (𝓝 α)) (ψ : ℝ → ℝ) (hψ : Continuous ψ) (hψ0 : ∀ u, 0 ≤ ψ u)
    (hsupp : ∃ δ : ℝ, 0 < δ ∧ ∀ u, u < δ ∨ 1 - δ < u → ψ u = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Q : (Fin n → Bool) → ℝ) (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ →
      MeasurePreserving shift μ μ →
      α * ∫ w, ψ (downFraction n w) ∂μ - ε ≤
        ∫ w, ψ (downFraction n w) * rejectProb (comboP true d Q) (a n) (firstMoves n w) ∂μ := by
  obtain ⟨δ, hδ, hδψ⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < 1) ∧ ∀ u, u < δ ∨ 1 - δ < u → ψ u = 0 := by
    obtain ⟨δ, h, h'⟩ := hsupp
    refine ⟨min δ (1 / 2), ⟨by positivity, (min_le_right _ _).trans_lt (by norm_num)⟩, fun u hu => ?_⟩
    have := min_le_left δ (1 / 2)
    exact h' u (hu.imp (fun h => by linarith) fun h => by linarith)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hψ.continuousOn
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 (by simp))
  have hCpos : 0 < C + 1 := by linarith
  have hψC : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ u ≤ C + 1 := fun u hu => by
    have := (le_abs_self _).trans (hC u hu); linarith
  set κ := min (α / 2) (ε / (8 * (C + 1))) with hκ
  have hκ0 : 0 < κ := lt_min (by linarith) (by positivity)
  have hκα : κ ≤ α / 2 := min_le_left _ _
  have hκC : κ * (C + 1) ≤ ε / 8 := by
    calc _ ≤ ε / (8 * (C + 1)) * (C + 1) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨r, hr, hrψ⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous hψ.continuousOn)
    (ε / 8) (by positivity)
  have hLn : Tendsto (fun n : ℕ => (gridSize n : ℝ) / n) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ tendsto_gridSize_div
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (0 : ℝ) < markerLen n := by exact_mod_cast markerLen_pos hn
    gcongr
    exact markerLen_le n
  have hlev : Tendsto (fun n => (1 - 2 * wgt n) * a n) atTop (𝓝 α) := by
    have h1 : Tendsto wgt atTop (𝓝 0) := by
      unfold wgt
      exact tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    simpa using ((h1.const_mul 2).const_sub 1).mul ha
  have hLinv : Tendsto (fun n => (C + 1) * (1 / (gridSize n : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_gridSize)).const_mul (C + 1)
  have hLm : Tendsto (fun n => (C + 1) * (2 * ((gridSize n : ℝ) / markerLen n))) atTop (𝓝 0) := by
    simpa using (tendsto_gridSize_div.const_mul 2).const_mul (C + 1)
  filter_upwards [eventually_ge_atTop 1, eventually_two_mul_markerLen_le,
    hLn.eventually_lt_const (show 0 < min r (δ / 2) from lt_min hr (by linarith [hδ.1])),
    hlev.eventually_const_le (show α - κ / 2 < α by linarith),
    (tendsto_markerErr (δ := δ / 2) (by linarith [hδ.1]) (by linarith [hδ.2])).eventually_le_const
      (show 0 < κ / 2 by linarith),
    hLinv.eventually_le_const (show 0 < ε / 8 by linarith),
    hLm.eventually_le_const (show 0 < ε / 8 by linarith)]
    with n hn h2m hnear hlevn herr hinv hLmn Q μ hμ hs
  set L := gridSize n with hL
  have hLr : (0 : ℝ) < L := by exact_mod_cast gridSize_pos hn
  have hακ : 0 ≤ α - κ := by linarith
  set b := ⌊(α - κ) * L⌋₊ with hb
  have hb1 : (b : ℝ) ≤ (α - κ) * L := Nat.floor_le (by positivity)
  have hb2 : (α - κ) * L - 1 ≤ b := by have := Nat.lt_floor_add_one ((α - κ) * L); linarith
  have hbL : b ≤ L := by
    have : (b : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  have hbL' : (b : ℝ) / L ≤ α - κ := by rwa [div_le_iff₀ hLr]
  have hbL2 : α - κ - 1 / L ≤ (b : ℝ) / L := by
    rw [le_div_iff₀ hLr, sub_mul, one_div, inv_mul_cancel₀ hLr.ne']; exact hb2
  have hstep := window_average_step (n := n) (μ := μ) hs hn (by omega) (ψ := ψ) (C := C + 1)
    (η := ε / 8) hCpos.le (by positivity) hψ0 hψC
    (fun u hu v hv huv => (hrψ u hu v hv
      ((Real.dist_eq u v).trans_lt (huv.trans_lt (hnear.trans_le (min_le_left _ _))))).le)
    (R := rejectProb (comboP true d Q) (a n)) (rejectProb_nonneg _ _) hbL ?_
  · have hI0 : 0 ≤ ∫ w, ψ (downFraction n w) ∂μ := integral_nonneg fun w => hψ0 _
    have hI1 : ∫ w, ψ (downFraction n w) ∂μ ≤ C + 1 := by
      calc _ ≤ ∫ _w, (C + 1) ∂μ := integral_mono
            (integrable_prefixFun fun x : Fin n → Bool => ψ ((downCount x : ℝ) / n))
            (integrable_const _)
            fun w => hψC _ ⟨downFraction_nonneg n w, downFraction_le_one n w⟩
        _ = _ := by simp
    set I := ∫ w, ψ (downFraction n w) ∂μ
    have e1 : (α - κ - 1 / L) * I ≤ (b : ℝ) / L * I := mul_le_mul_of_nonneg_right hbL2 hI0
    have e2 : κ * I ≤ κ * (C + 1) := mul_le_mul_of_nonneg_left hI1 hκ0.le
    have e3 : 1 / (L : ℝ) * I ≤ (C + 1) * (1 / L) := by
      rw [mul_comm (C + 1)]; exact mul_le_mul_of_nonneg_left hI1 (by positivity)
    have e4 : (α - κ - 1 / L) * I = α * I - κ * I - 1 / L * I := by ring
    rw [← hL] at hstep
    linarith
  · intro w hw i hi hscore
    have hU : δ ≤ downFraction n w ∧ downFraction n w ≤ 1 - δ := by
      constructor <;> by_contra h <;> push Not at h
      · exact hw (hδψ _ (Or.inl h))
      · exact hw (hδψ _ (Or.inr h))
    have h3 : |downFraction n (shift^[i] w) - downFraction n w| ≤ δ / 2 :=
      (abs_downFraction_shift_sub_le n i w).trans (((by gcongr : (i : ℝ) / n ≤ (L : ℝ) / n)).trans
        (hnear.le.trans (min_le_right _ _)))
    obtain ⟨h4, h5⟩ := abs_le.1 h3
    have h6 := markerP_le hn (by omega) (show 0 < δ / 2 by linarith [hδ.1]) (window n i w)
      (show δ / 2 ≤ downFraction n (shift^[i] w) by linarith)
      (show downFraction n (shift^[i] w) ≤ 1 - δ / 2 by linarith)
    refine rejectProb_eq_one fun t => (comboP_le_score true d Q _ t).trans ?_
    rw [div_le_iff₀ (one_sub_two_wgt_pos n), mul_comm]
    simp only [scoreP, ite_true]
    have h7 : markerErr (δ / 2) n = (gridSize n : ℝ) / markerLen n +
      (n + 1) * (1 - (δ / 2) ^ markerLen n) ^ (n / markerLen n) := rfl
    rw [← h7] at h6
    linarith

end Marker

end

end OnePriceHistoryVersusEveryRisk
