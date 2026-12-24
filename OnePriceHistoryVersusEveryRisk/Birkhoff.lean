/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic

/-!
# The pointwise ergodic theorem

Birkhoff's theorem for an ergodic map that preserves a probability measure. The main step is that the
orbit sums of a function with negative integral are almost surely bounded above.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The running maxima of the orbit sums: `peak f T n ω` is the largest of the sums of
`f ω, f (T ω), …` over the first `1, …, n + 1` points. -/
def peak {Ω : Type*} (f : Ω → ℝ) (T : Ω → Ω) : ℕ → Ω → ℝ
  | 0, ω => f ω
  | n + 1, ω => f ω + max 0 (peak f T n (T ω))

section

variable {Ω : Type*} {f : Ω → ℝ} {T : Ω → Ω}

lemma orbitSum_succ (f : Ω → ℝ) (T : Ω → Ω) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (n + 1), f (T^[i] ω) =
      f ω + ∑ i ∈ Finset.range n, f (T^[i] (T ω)) := by
  rw [Finset.sum_range_succ', add_comm]
  simp [Function.iterate_succ_apply]

lemma peak_le_succ (n : ℕ) (ω : Ω) : peak f T n ω ≤ peak f T (n + 1) ω := by
  induction n generalizing ω with
  | zero => simp only [peak]; linarith [le_max_left 0 (f (T ω))]
  | succ n ih =>
    simp only [peak]
    have := max_le_max (le_refl (0 : ℝ)) (ih (T ω))
    simp only [peak] at this
    linarith

lemma orbitSum_le_peak (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range (n + 1), f (T^[i] ω) ≤ peak f T n ω := by
  induction n generalizing ω with
  | zero => simp [peak]
  | succ n ih =>
    rw [orbitSum_succ]
    simp only [peak]
    linarith [ih (T ω), le_max_right 0 (peak f T n (T ω))]

lemma peak_mono (ω : Ω) : Monotone fun n => peak f T n ω :=
  monotone_nat_of_le_succ fun n => peak_le_succ n ω

variable [MeasurableSpace Ω] {μ : Measure Ω}

lemma measurable_peak (hf : Measurable f) (hT : Measurable T) (n : ℕ) :
    Measurable (peak f T n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact hf.add (measurable_const.max (ih.comp hT))

lemma integrable_peak (hf : Integrable f μ) (hT : MeasurePreserving T μ μ) (n : ℕ) :
    Integrable (peak f T n) μ := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    have h := (hT.integrable_comp_of_integrable ih).pos_part
    refine (hf.add h).congr (Eventually.of_forall fun ω => ?_)
    simp [peak, max_comm]

/-- If the integral of `f` is negative, the orbit sums of `f` are almost surely bounded above. -/
lemma ae_bddAbove_orbitSum [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hfm : Measurable f)
    (hf : Integrable f μ) (hneg : ∫ ω, f ω ∂μ < 0) :
    ∀ᵐ ω ∂μ, BddAbove (Set.range fun n : ℕ => ∑ i ∈ Finset.range n, f (T^[i] ω)) := by
  set s : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range n, f (T^[i] ω) with hs
  have hsm : ∀ n, Measurable (s n) := fun n =>
    Finset.measurable_fun_sum _ fun i _ => hfm.comp (hT.measurable.iterate i)
  set E : Set Ω := {ω | ¬ BddAbove (Set.range fun n => s n ω)} with hE
  have hEm : MeasurableSet E := (measurableSet_bddAbove_range hsm).compl
  have hinv : T ⁻¹' E = E := by
    ext ω
    simp only [hE, Set.mem_preimage, Set.mem_ofPred_eq, not_iff_not]
    have key : ∀ n, s (n + 1) ω = f ω + s n (T ω) := fun n => orbitSum_succ f T n ω
    constructor
    · rintro ⟨B, hB⟩
      refine ⟨max 0 (f ω + B), ?_⟩
      rintro _ ⟨n, rfl⟩
      cases n with
      | zero => simp [hs]
      | succ n =>
        refine le_max_of_le_right ?_
        change s (n + 1) ω ≤ _
        rw [key]
        linarith [hB ⟨n, rfl⟩]
    · rintro ⟨B, hB⟩
      refine ⟨B - f ω, ?_⟩
      rintro _ ⟨n, rfl⟩
      have := hB ⟨n + 1, rfl⟩
      simp only [key] at this
      change s n (T ω) ≤ _
      linarith
  rcases (hT.toPreErgodic.ae_mem_or_ae_notMem hEm.nullMeasurableSet (by rw [hinv])).symm with h | hall
  · filter_upwards [h] with ω hω
    by_contra hcon
    exact hω hcon
  · exfalso
    -- on `E` the peaks along the image orbit are eventually nonnegative
    have hlim : Tendsto (fun n => ∫ ω, (f ω + max 0 (-(peak f T n (T ω)))) ∂μ) atTop
        (𝓝 (∫ ω, f ω ∂μ)) := by
      have hfT : Integrable (fun ω => f (T ω)) μ :=
        hT.toMeasurePreserving.integrable_comp_of_integrable hf
      refine tendsto_integral_of_dominated_convergence (fun ω => |f ω| + |f (T ω)|) ?_
        (hf.abs.add hfT.abs) ?_ ?_
      · intro n
        exact (hfm.add (measurable_const.max
          ((measurable_peak hfm hT.measurable n).comp hT.measurable).neg)).aestronglyMeasurable
      · intro n
        refine Eventually.of_forall fun ω => ?_
        have h1 : f (T ω) ≤ peak f T n (T ω) := peak_mono (T ω) (Nat.zero_le n)
        rw [Real.norm_eq_abs]
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_of_nonneg (le_max_left _ _)]
        refine max_le (abs_nonneg _) ?_
        exact (neg_le_neg h1).trans (neg_le_abs _)
      · filter_upwards [hall] with ω hω
        have hω' : T ω ∈ E := by rw [← Set.mem_preimage, hinv]; exact hω
        obtain ⟨_, ⟨n, rfl⟩, hn⟩ := not_bddAbove_iff.1 hω' 0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop n] with m hm
        have h0 : 0 ≤ peak f T m (T ω) := by
          cases n with
          | zero => simp [hs] at hn
          | succ n =>
            exact hn.le.trans ((orbitSum_le_peak n (T ω)).trans (peak_mono (T ω) (by omega)))
        rw [max_eq_left (by linarith), add_zero]
    have hpos : ∀ n, 0 ≤ ∫ ω, (f ω + max 0 (-(peak f T n (T ω)))) ∂μ := by
      intro n
      have h1 : ∀ ω, f ω + max 0 (-(peak f T n (T ω))) = peak f T (n + 1) ω - peak f T n (T ω) := by
        intro ω
        simp only [peak]
        rcases le_total 0 (peak f T n (T ω)) with h | h
        · rw [max_eq_left (by linarith), max_eq_right h]; ring
        · rw [max_eq_right (by linarith), max_eq_left h]; ring
      have h2 := integrable_peak hf hT.toMeasurePreserving n
      have h3 : ∫ ω, peak f T n (T ω) ∂μ = ∫ ω, peak f T n ω ∂μ := by
        have := integral_map (μ := μ) hT.measurable.aemeasurable (f := peak f T n)
          (measurable_peak hfm hT.measurable n).aestronglyMeasurable
        rw [← this, hT.map_eq]
      simp_rw [h1]
      have h4 : Integrable (fun ω => peak f T n (T ω)) μ :=
        hT.toMeasurePreserving.integrable_comp_of_integrable h2
      rw [integral_sub (integrable_peak hf hT.toMeasurePreserving (n + 1)) h4, h3, sub_nonneg]
      exact integral_mono h2 (integrable_peak hf hT.toMeasurePreserving (n + 1))
        fun ω => peak_le_succ n ω
    linarith [ge_of_tendsto' hlim hpos]

lemma ae_eventually_average_le [IsProbabilityMeasure μ] (hT : Ergodic T μ) (hfm : Measurable f)
    (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      (∑ i ∈ Finset.range n, f (T^[i] ω)) / n ≤ ∫ ω, f ω ∂μ + ε := by
  have h : ∀ k : ℕ, ∀ᵐ ω ∂μ, BddAbove (Set.range fun n : ℕ =>
      ∑ i ∈ Finset.range n, (f (T^[i] ω) - (∫ ω, f ω ∂μ + 1 / ((k : ℝ) + 1)))) := by
    intro k
    refine ae_bddAbove_orbitSum (f := fun ω => f ω - (∫ ω, f ω ∂μ + 1 / ((k : ℝ) + 1))) hT
      (hfm.sub measurable_const) (hf.sub (integrable_const _)) ?_
    rw [integral_sub hf (integrable_const _)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  filter_upwards [ae_all_iff.2 h] with ω hω ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨B, hB⟩ := hω k
  have hlim : Tendsto (fun n : ℕ => B / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat B
  filter_upwards [hlim.eventually (gt_mem_nhds (half_pos hε)), eventually_gt_atTop 0] with n h1 h2
  have h3 := hB ⟨n, rfl⟩
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h3
  have hn : (0 : ℝ) < n := by exact_mod_cast h2
  rw [div_le_iff₀ hn]
  rw [div_lt_iff₀ hn] at h1
  nlinarith

end

/-- **Birkhoff's ergodic theorem** for an ergodic probability-preserving map. -/
theorem tendsto_average_of_ergodic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → Ω} (hT : Ergodic T μ) {f : Ω → ℝ} (hf : Integrable f μ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, f (T^[i] ω)) / n) atTop
      (𝓝 (∫ ω, f ω ∂μ)) := by
  obtain ⟨g, hgm, hfg⟩ := hf.1.aemeasurable
  have hg : Integrable g μ := hf.congr hfg
  have hall : ∀ᵐ ω ∂μ, ∀ i : ℕ, f (T^[i] ω) = g (T^[i] ω) := ae_all_iff.2 fun i =>
    (hT.toMeasurePreserving.iterate i).quasiMeasurePreserving.ae_eq_comp hfg
  filter_upwards [hall, ae_eventually_average_le hT hgm hg,
    ae_eventually_average_le hT hgm.neg hg.neg] with ω h0 h1 h2
  simp_rw [h0, integral_congr_ae hfg]
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have := h2 ((∫ ω, g ω ∂μ - b) / 2) (by linarith)
    filter_upwards [this] with n hn
    simp only [Pi.neg_apply, Finset.sum_neg_distrib, neg_div, integral_neg] at hn
    linarith
  · have := h1 ((b - ∫ ω, g ω ∂μ) / 2) (by linarith)
    filter_upwards [this] with n hn
    linarith


end

end OnePriceHistoryVersusEveryRisk
