/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Upper
public import OnePriceHistoryVersusEveryRisk.Formulas
public import Mathlib.Analysis.Convex.Integral

/-!
# The upper bound on guaranteed power

Outside the critical case, the worst rejection probability of a test of level `α_n` is at most the
minimum of `∫ f_s dν` over `ℱ(q,H)` up to an error that tends to zero.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d q H : ℝ}

/-- The mixture `(1 - t) ν₁ + t ν₂`. -/
def mix (t : ℝ) (ν₁ ν₂ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂

lemma integral_mix {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) {ν₁ ν₂ : Measure ℝ} {f : ℝ → ℝ}
    (hf₁ : Integrable f ν₁) (hf₂ : Integrable f ν₂) :
    ∫ u, f u ∂(mix t ν₁ ν₂) = (1 - t) * ∫ u, f u ∂ν₁ + t * ∫ u, f u ∂ν₂ := by
  rw [mix, integral_add_measure (hf₁.smul_measure ENNReal.ofReal_ne_top)
    (hf₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- A continuous function is integrable for a finite measure carried by `[0,1]`. -/
lemma integrable_of_carried {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0)
    {f : ℝ → ℝ} (hf : Continuous f) : Integrable f ν := by
  have h : ν.restrict (Set.Icc 0 1) = ν := Measure.restrict_eq_self_of_ae_mem (by
    rw [ae_iff]; exact hν)
  rw [← h]
  exact hf.continuousOn.integrableOn_compact isCompact_Icc

lemma Feasible.mix {q₁ q₂ H₁ H₂ t : ℝ} {ν₁ ν₂ : Measure ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hν₁ : Feasible q₁ H₁ ν₁) (hν₂ : Feasible q₂ H₂ ν₂) :
    Feasible ((1 - t) * q₁ + t * q₂) ((1 - t) * H₁ + t * H₂)
      (OnePriceHistoryVersusEveryRisk.mix t ν₁ ν₂) := by
  obtain ⟨p₁, c₁, m₁, e₁⟩ := hν₁
  obtain ⟨p₂, c₂, m₂, e₂⟩ := hν₂
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [OnePriceHistoryVersusEveryRisk.mix, Measure.coe_add, Measure.coe_smul, Pi.add_apply,
      Pi.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by linarith) h0]; simp
  · simp [OnePriceHistoryVersusEveryRisk.mix, c₁, c₂]
  · rw [integral_mix (f := fun u => u) h0 h1 (integrable_of_carried c₁ continuous_id)
      (integrable_of_carried c₂ continuous_id), m₁, m₂]
  · rw [integral_mix h0 h1 (integrable_of_carried c₁ Real.binEntropy_continuous)
      (integrable_of_carried c₂ Real.binEntropy_continuous)]
    have : 0 ≤ 1 - t := by linarith
    gcongr

lemma Feasible.mono {H' : ℝ} {ν : Measure ℝ} (h : Feasible q H ν) (hH : H' ≤ H) :
    Feasible q H' ν := ⟨h.1, h.2.1, h.2.2.1, hH.trans h.2.2.2⟩

/-- At the largest entropy rate the only admissible frequency law is the point mass at `q`. -/
lemma feasible_max_eq_dirac {ν : Measure ℝ} (h : Feasible q (Real.binEntropy q) ν) :
    ν = Measure.dirac q := by
  obtain ⟨p, c, m, e⟩ := h
  have hi : Integrable (fun u : ℝ => u) ν := integrable_of_carried c continuous_id
  have hh : Integrable (Real.binEntropy ∘ fun u : ℝ => u) ν :=
    integrable_of_carried c Real.binEntropy_continuous
  have hs : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact c
  have hJ := Real.strictConcave_binEntropy.ae_eq_const_or_lt_map_average
    Real.binEntropy_continuous.continuousOn isClosed_Icc hs hi hh
  simp only [average_eq_integral, m] at hJ
  rcases hJ with hJ | hJ
  · have : ν = ν.map (fun u : ℝ => u) := (Measure.map_id').symm
    rw [this, Measure.map_congr hJ]
    change ν.map (fun _ => q) = _
    rw [Measure.map_const, measure_univ, one_smul]
  · exact absurd e (not_le.2 hJ)

/-- If `H = h(q)` and the cutoff is `q > d`, then the case is critical. -/
lemma critical_of_cutoff_eq (h0 : 0 < d) (h1 : d < 1) {c : ℝ≥0∞} (hq1 : q < 1) (hdq : d < q)
    (hz : cutoff d c = q) : Critical d q (Real.binEntropy q) c := by
  refine ⟨rfl, hdq, le_antisymm ?_ (klBin_le_of_le_cutoff h0 h1 hdq.le hz.ge)⟩
  have hcont : ContinuousWithinAt (fun u => ENNReal.ofReal (klBin u d)) (Set.Ioc q 1) q :=
    ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((continuousOn_klBin h0 h1 q ⟨by linarith, hq1.le⟩).mono fun u hu =>
        ⟨by linarith [hu.1], hu.2⟩)
  have hne : (𝓝[Set.Ioc q 1] q).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT hq1]; infer_instance
  refine ge_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  exact (lt_klBin_of_cutoff_lt h0 h1 (hz ▸ hu.1) hu.2).le

/-- Rejection probabilities under a three-point mixture of product laws. -/
lemma integral_iidPower_pointMix {n : ℕ} {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (x₀ x₁ x₂ : ℝ) (φ : (Fin n → Bool) → ℝ) :
    ∫ u, iidPower u φ ∂(pointMix w₀ w₁ w₂ x₀ x₁ x₂) =
      w₀ * iidPower x₀ φ + w₁ * iidPower x₁ φ + w₂ * iidPower x₂ φ :=
  integral_pointMix h0 h1 h2 _ _ _ _

private lemma mix_bound {η t A B x y : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hAB : A ≤ B) (hB : 0 ≤ B) (hx : x ≤ 1) (hy : y ≤ 1) :
    (1 - η) * ((1 - t) * A + t * x) + η * y ≤ B + t + η := by
  have h1 : (1 - t) * A ≤ (1 - t) * B := mul_le_mul_of_nonneg_left hAB (by linarith)
  have h2 : t * x ≤ t * 1 := mul_le_mul_of_nonneg_left hx ht0
  have h3 : 0 ≤ t * B := mul_nonneg ht0 hB
  have h4 : (1 - η) * ((1 - t) * A + t * x) ≤ (1 - η) * (B + t) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have h5 : η * y ≤ η * 1 := mul_le_mul_of_nonneg_left hy hη0
  have h6 : 0 ≤ η * (B + t) := by positivity
  linarith

private lemma exists_feasible_power_le_aux (h0 : 0 < d) (h1 : d < 1) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) (det : Bool) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) (hcr : ¬ Critical d q H c) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν, Feasible q H ν ∧ ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
      IsTest det (powerNull d n) (a n) φ →
        ∫ u, iidPower u φ ∂ν ≤ mixValue det α (cutoff d c) q H + 3 * ε := by
  have hz := le_cutoff (c := c) h0 h1
  have hz1 := cutoff_le_one (c := c) h0 h1
  set z := cutoff d c with hzdef
  obtain ⟨w₀, w₁, w₂, u₁, u₂, hw0, hw1, hw2, hw, hu1, hu1z, hu2, hu21, hu2z, hmin⟩ :=
    three_frequencies_suffice_proof det α z q H ha.2.1 ha.2.2.1 (h0.trans_le hz) hz1 hq0 hq1 hH0 hH1
  have hval : mixValue det α z q H =
      w₀ * cost det α z 0 + w₁ * cost det α z u₁ + w₂ * cost det α z u₂ := by
    rw [← hmin.2, integral_pointMix hw0 hw1 hw2]
  have hmean : w₁ * u₁ + w₂ * u₂ = q := by
    have := hmin.1.2.2.1
    rw [integral_pointMix hw0 hw1 hw2 _ _ _ fun u => u] at this; linarith
  have hent : H ≤ w₁ * Real.binEntropy u₁ + w₂ * Real.binEntropy u₂ := by
    have := hmin.1.2.2.2
    rw [integral_pointMix hw0 hw1 hw2] at this
    simpa using this
  have hf0 := eventually_iidPower_le_cost h0 h1 ha det le_rfl zero_le_one
    (fun h => absurd h.1 (not_lt.2 h0.le)) hε
  have hf2 : w₂ ≠ 0 → ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
      IsTest det (powerNull d n) (a n) φ → iidPower u₂ φ ≤ cost det α z u₂ + ε := fun h =>
    eventually_iidPower_le_cost h0 h1 ha det hu2 hu21
      (fun h' => absurd h'.2 (hu2z.resolve_left h).ne') hε
  have hf2' : ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
      IsTest det (powerNull d n) (a n) φ → w₂ * iidPower u₂ φ ≤ w₂ * (cost det α z u₂ + ε) := by
    by_cases h : w₂ = 0
    · simp [h]
    · filter_upwards [hf2 h] with n hn φ hφ
      exact mul_le_mul_of_nonneg_left (hn φ hφ) hw2
  by_cases hatom : w₁ ≠ 0 ∧ d < u₁ ∧ u₁ = z
  · obtain ⟨hw1', hdu, huz⟩ := hatom
    have hw1p : 0 < w₁ := lt_of_le_of_ne hw1 (Ne.symm hw1')
    have hα : α = 0 := level_eq_zero_of_lt_cutoff h0 h1 ha (hdu.trans_eq huz)
    have hu11 : u₁ ≤ 1 := huz.le.trans hz1
    rcases hH1.eq_or_lt with hHe | hHl
    · -- the critical case is excluded
      exfalso
      have hd := feasible_max_eq_dirac (hHe ▸ hmin.1)
      have hpos : u₁ = q := by
        by_contra hne
        have h1' : (pointMix w₀ w₁ w₂ 0 u₁ u₂) {u₁} ≠ 0 := by
          simp only [pointMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
            Measure.dirac_apply' _ (measurableSet_singleton u₁), smul_eq_mul]
          simp [hw1p]
        rw [hd, Measure.dirac_apply' _ (measurableSet_singleton u₁)] at h1'
        simp [Ne.symm hne] at h1'
      exact hcr (hHe ▸ critical_of_cutoff_eq h0 h1 hq1 (hpos ▸ hdu) (huz.symm.trans hpos))
    · -- move the atom slightly to the left and restore the mean
      have hlim : ∃ s : ℝ, 0 < s ∧ s < u₁ - d ∧ w₁ * s / (1 - q + w₁ * s) ≤ ε ∧
          H ≤ (1 - min ε 1) * ((1 - w₁ * s / (1 - q + w₁ * s)) *
            (w₁ * Real.binEntropy (u₁ - s) + w₂ * Real.binEntropy u₂)) +
              min ε 1 * Real.binEntropy q := by
        have hq' : (1 : ℝ) - q ≠ 0 := by linarith
        have hc1 : ContinuousAt (fun s : ℝ => w₁ * s / (1 - q + w₁ * s)) 0 := by
          refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hq')
        have hc2 : ContinuousAt (fun s : ℝ => (1 - min ε 1) * ((1 - w₁ * s / (1 - q + w₁ * s)) *
            (w₁ * Real.binEntropy (u₁ - s) + w₂ * Real.binEntropy u₂)) +
              min ε 1 * Real.binEntropy q) 0 := by
          have : Continuous fun s : ℝ => w₁ * Real.binEntropy (u₁ - s) + w₂ * Real.binEntropy u₂ := by
            have := Real.binEntropy_continuous
            fun_prop
          exact ((continuousAt_const.mul ((continuousAt_const.sub hc1).mul this.continuousAt))).add
            continuousAt_const
        have hm : 0 < min ε 1 := lt_min hε one_pos
        have hm1 : min ε 1 ≤ 1 := min_le_right _ _
        have e1 := hc1.tendsto.eventually_lt_const (u := ε) (by simpa using hε)
        have e2 := hc2.tendsto.eventually_const_lt (u := H) (by
          simp only [mul_zero, zero_div, sub_zero, one_mul, add_zero]
          nlinarith)
        have e3 : ∀ᶠ s : ℝ in 𝓝 0, s < u₁ - d := eventually_lt_nhds (by linarith)
        have e4 := ((e1.and e2).and e3).filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0))
        obtain ⟨s, hs, hs0⟩ := (e4.and self_mem_nhdsWithin).exists
        exact ⟨s, hs0, hs.2, hs.1.1.le, hs.1.2.le⟩
      obtain ⟨s, hs0, hsd, hst, hsH⟩ := hlim
      set t := w₁ * s / (1 - q + w₁ * s) with ht
      have hws : 0 < w₁ * s := mul_pos hw1p hs0
      have hden : 0 < 1 - q + w₁ * s := by linarith
      have ht0 : 0 ≤ t := (div_pos hws hden).le
      have ht1 : t ≤ 1 := (div_le_one hden).2 (by linarith)
      set η := min ε 1 with hη
      have hη0 : 0 ≤ η := le_min hε.le zero_le_one
      have hη1 : η ≤ 1 := min_le_right _ _
      have hF1 : Feasible (q - w₁ * s) (w₁ * Real.binEntropy (u₁ - s) + w₂ * Real.binEntropy u₂)
          (pointMix w₀ w₁ w₂ 0 (u₁ - s) u₂) :=
        feasible_pointMix hw0 hw1 hw2 hw ⟨le_rfl, zero_le_one⟩ ⟨by linarith, by linarith⟩ ⟨hu2, hu21⟩
          (by rw [← hmean]; ring) (by simp)
      have hF2 := hF1.mix ht0 ht1 (feasible_dirac (q := 1) (H := 0) zero_le_one le_rfl (by simp))
      have hF3 := hF2.mix hη0 hη1 (feasible_dirac (H := Real.binEntropy q) hq0.le hq1.le le_rfl)
      have hmeq : (1 - η) * ((1 - t) * (q - w₁ * s) + t * 1) + η * q = q := by
        have : (1 - t) * (q - w₁ * s) + t * 1 = q := by
          rw [ht]; field_simp; ring
        rw [this]; ring
      rw [hmeq] at hF3
      refine ⟨_, hF3.mono (hsH.trans_eq (by ring)), ?_⟩
      have hε' : 0 < ε := hε
      have hf1 := eventually_iidPower_le_cost h0 h1 ha det (u := u₁ - s) (by linarith) (by linarith)
        (fun h' => absurd (h'.2.trans huz.symm) (by linarith)) hε
      have hcz : ∀ u, u ≤ z → cost det α z u = 0 := by
        intro u hu; rw [cost, ite_eq_right (not_lt.2 hu), hα, ite_self]
      rw [hcz 0 (by linarith)] at hf0
      rw [hcz (u₁ - s) (by linarith)] at hf1
      rw [hcz 0 (by linarith), hcz u₁ huz.le, mul_zero, mul_zero, zero_add, zero_add] at hval
      have hc2 := cost_nonneg (det := det) (z := z) ha.2.1 u₂
      filter_upwards [hf0, hf1, hf2'] with n h0n h1n h2n φ hφ
      have hφ1 : ∀ x, φ x ≤ 1 := fun x => (hφ.1 x).2
      have hcont := continuous_iidPower φ
      have p1 := hF1.1
      have p2 := hF2.1
      have k1 := (feasible_dirac (q := 1) (H := 0) zero_le_one le_rfl (by simp)).2.1
      have k2 := (feasible_dirac (H := Real.binEntropy q) hq0.le hq1.le le_rfl).2.1
      rw [integral_mix hη0 hη1 (integrable_of_carried hF2.2.1 hcont) (integrable_of_carried k2 hcont),
        integral_mix ht0 ht1 (integrable_of_carried hF1.2.1 hcont) (integrable_of_carried k1 hcont),
        integral_dirac, integral_dirac,
        integral_iidPower_pointMix hw0 hw1 hw2, hval]
      have b0 := mul_le_mul_of_nonneg_left (h0n φ hφ) hw0
      have b1 := mul_le_mul_of_nonneg_left (h1n φ hφ) hw1
      have b2 := h2n φ hφ
      have b3 := iidPower_le_one zero_le_one le_rfl hφ1
      have b4 := iidPower_le_one hq0.le hq1.le hφ1
      have h3 : w₀ * ε + w₁ * ε + w₂ * ε = ε := by rw [← add_mul, ← add_mul, hw, one_mul]
      set A := w₀ * iidPower 0 φ + w₁ * iidPower (u₁ - s) φ + w₂ * iidPower u₂ φ with hA
      set B := w₂ * cost det α z u₂ + ε with hB
      have hAB : A ≤ B := by rw [hA, hB]; linarith
      have hB0 : 0 ≤ B := by rw [hB]; positivity
      have hηε : η ≤ ε := min_le_left _ _
      have := mix_bound hη0 hη1 ht0 ht1 hAB hB0 b3 b4
      linarith
  · refine ⟨_, hmin.1, ?_⟩
    have hf1 : ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
        IsTest det (powerNull d n) (a n) φ → w₁ * iidPower u₁ φ ≤ w₁ * (cost det α z u₁ + ε) := by
      by_cases h : w₁ = 0
      · simp [h]
      · filter_upwards [eventually_iidPower_le_cost h0 h1 ha det hu1.le (hu1z.trans hz1)
          (fun h' => hatom ⟨h, h'⟩) hε] with n hn φ hφ
        exact mul_le_mul_of_nonneg_left (hn φ hφ) hw1
    filter_upwards [hf0, hf1, hf2'] with n h0n h1n h2n φ hφ
    rw [integral_iidPower_pointMix hw0 hw1 hw2, hval]
    have := mul_le_mul_of_nonneg_left (h0n φ hφ) hw0
    have h3 : w₀ * ε + w₁ * ε + w₂ * ε = ε := by rw [← add_mul, ← add_mul, hw, one_mul]
    linarith [h1n φ hφ, h2n φ hφ]

/-- **The upper bound outside the critical case.** Let the levels have limit `α` and exponent `c`.
For every `ε > 0` and all large `n`, every test of level `α_n` for the power-utility null has, for
some frequency law `ν ∈ ℱ(q,H)`, a mean rejection probability `∫ e_n(u) ν(du)` below the minimum of
`∫ f_s dν` plus `ε`. The law `ν` does not depend on `n` or on the test. -/
theorem exists_feasible_power_le (h0 : 0 < d) (h1 : d < 1) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) (det : Bool) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) (hcr : ¬ Critical d q H c) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν, Feasible q H ν ∧ ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
      IsTest det (powerNull d n) (a n) φ →
        ∫ u, iidPower u φ ∂ν ≤ mixValue det α (cutoff d c) q H + ε := by
  obtain ⟨ν, hν, h⟩ := exists_feasible_power_le_aux h0 h1 ha det hq0 hq1 hH0 hH1 hcr
    (show 0 < ε / 3 by linarith)
  refine ⟨ν, hν, ?_⟩
  filter_upwards [h] with n hn φ hφ
  linarith [hn φ hφ]

end

end OnePriceHistoryVersusEveryRisk
