/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic

/-!
# Bernoulli divergence and the cutoff
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {c : ℝ≥0∞}

/-- For `a ≥ 0` and `b > 0`, `a log (a/b) ≥ a - b`, strictly if `a ≠ b`. -/
lemma sub_lt_mul_log_div {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hab : a ≠ b) :
    a - b < a * Real.log (a / b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simpa using hb
  have h1 : Real.log (b / a) < b / a - 1 := by
    refine Real.log_lt_sub_one_of_pos (by positivity) fun h => hab ?_
    rw [div_eq_one_iff_eq ha.ne'] at h
    exact h.symm
  have h2 : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
  have h3 : a * Real.log (b / a) < a * (b / a - 1) := mul_lt_mul_of_pos_left h1 ha
  have h4 : a * (b / a - 1) = b - a := by field_simp
  rw [h2]; linarith

lemma klBin_self (h0 : 0 < d) (h1 : d < 1) : klBin d d = 0 := by
  simp [klBin, div_self h0.ne', div_self (by linarith : (1 - d) ≠ 0)]

/-- The divergence through the binary entropy. -/
lemma klBin_eq (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    klBin u d = -Real.binEntropy u - u * Real.log d - (1 - u) * Real.log (1 - d) := by
  have h2 : (0 : ℝ) < 1 - d := by linarith
  have e1 : u * Real.log (u / d) = u * Real.log u - u * Real.log d := by
    rcases hu0.eq_or_lt with rfl | hu
    · simp
    · rw [Real.log_div hu.ne' h0.ne']; ring
  have e2 : (1 - u) * Real.log ((1 - u) / (1 - d)) =
      (1 - u) * Real.log (1 - u) - (1 - u) * Real.log (1 - d) := by
    rcases hu1.eq_or_lt with rfl | hu
    · simp
    · rw [Real.log_div (by linarith) h2.ne']; ring
  rw [klBin, e1, e2, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  simp only [Real.negMulLog]
  ring

lemma continuousOn_klBin (h0 : 0 < d) (h1 : d < 1) :
    ContinuousOn (fun u => klBin u d) (Set.Icc 0 1) := by
  have h : ContinuousOn (fun u => -Real.binEntropy u - u * Real.log d - (1 - u) * Real.log (1 - d))
      (Set.Icc 0 1) := by
    have := Real.binEntropy_continuous
    fun_prop
  exact h.congr fun u hu => klBin_eq h0 h1 hu.1 hu.2

lemma klBin_pos (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hne : u ≠ d) :
    0 < klBin u d := by
  have e1 := sub_lt_mul_log_div hu0 h0 hne
  have e2 := sub_lt_mul_log_div (a := 1 - u) (b := 1 - d) (by linarith) (by linarith)
    fun h => hne (by linarith)
  unfold klBin; linarith

lemma klBin_nonneg (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ klBin u d := by
  by_cases h : u = d
  · rw [h, klBin_self h0 h1]
  · exact (klBin_pos h0 h1 hu0 hu1 h).le

lemma strictMonoOn_klBin (h0 : 0 < d) (h1 : d < 1) :
    StrictMonoOn (fun u => klBin u d) (Set.Icc d 1) := by
  have hc : StrictConvexOn ℝ (Set.Icc 0 1) fun u => klBin u d := by
    refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab => ?_⟩
    have hz := convex_Icc (0 : ℝ) 1 hx hy ha.le hb.le hab
    have h := Real.strictConcave_binEntropy.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h hz ⊢
    rw [klBin_eq h0 h1 hx.1 hx.2, klBin_eq h0 h1 hy.1 hy.2, klBin_eq h0 h1 hz.1 hz.2]
    have hb' : b = 1 - a := by linarith
    subst hb'
    nlinarith
  intro u hu v hv huv
  have hv0 : 0 < klBin v d :=
    klBin_pos h0 h1 (h0.le.trans hv.1) hv.2 (hu.1.trans_lt huv).ne'
  change klBin u d < klBin v d
  rcases hu.1.eq_or_lt with rfl | hdu
  · rwa [klBin_self h0 h1]
  have hdv : 0 < v - d := by linarith
  have ha : 0 < (v - u) / (v - d) := div_pos (by linarith) hdv
  have hb : 0 < (u - d) / (v - d) := div_pos (by linarith) hdv
  have h := hc.2 (show d ∈ Set.Icc (0 : ℝ) 1 from ⟨h0.le, h1.le⟩)
    (show v ∈ Set.Icc (0 : ℝ) 1 from ⟨h0.le.trans hv.1, hv.2⟩) (hdu.trans huv).ne ha hb
    (by field_simp; ring)
  have e : ((v - u) / (v - d)) • d + ((u - d) / (v - d)) • v = u := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  beta_reduce at h
  rw [klBin_self h0 h1] at h
  have hle : (u - d) / (v - d) ≤ 1 := (div_le_one hdv).2 (by linarith)
  simp only [smul_eq_mul, mul_zero, zero_add] at h
  nlinarith

lemma bddAbove_cutoff (d : ℝ) (c : ℝ≥0∞) :
    BddAbove {u | d ≤ u ∧ u ≤ 1 ∧ ENNReal.ofReal (klBin u d) ≤ c} := ⟨1, fun _ h => h.2.1⟩

lemma le_cutoff (h0 : 0 < d) (h1 : d < 1) : d ≤ cutoff d c := by
  refine le_csSup (bddAbove_cutoff d c) ⟨le_rfl, h1.le, ?_⟩
  rw [klBin_self h0 h1]; simp

lemma cutoff_le_one (h0 : 0 < d) (h1 : d < 1) : cutoff d c ≤ 1 := by
  refine csSup_le ⟨d, le_rfl, h1.le, ?_⟩ fun _ h => h.2.1
  rw [klBin_self h0 h1]; simp

lemma klBin_le_of_le_cutoff (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu : d ≤ u) (huz : u ≤ cutoff d c) :
    ENNReal.ofReal (klBin u d) ≤ c := by
  have hz1 := cutoff_le_one (c := c) h0 h1
  have hmono := strictMonoOn_klBin h0 h1
  have key : ∀ v, d ≤ v → v < cutoff d c → ENNReal.ofReal (klBin v d) ≤ c := by
    intro v hv hvz
    obtain ⟨w, hw, hvw⟩ := exists_lt_of_lt_csSup
      (s := {u | d ≤ u ∧ u ≤ 1 ∧ ENNReal.ofReal (klBin u d) ≤ c})
      ⟨d, le_rfl, h1.le, by rw [klBin_self h0 h1]; simp⟩ hvz
    exact (ENNReal.ofReal_le_ofReal
      (hmono ⟨hv, hvw.le.trans hw.2.1⟩ ⟨hw.1, hw.2.1⟩ hvw).le).trans hw.2.2
  rcases huz.lt_or_eq with h | h
  · exact key u hu h
  rcases hu.eq_or_lt with rfl | hdu
  · rw [klBin_self h0 h1]; simp
  have hu1 : u ≤ 1 := huz.trans hz1
  have hcont : Tendsto (fun v => ENNReal.ofReal (klBin v d)) (𝓝[Set.Ico d u] u)
      (𝓝 (ENNReal.ofReal (klBin u d))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    exact ((continuousOn_klBin h0 h1) u ⟨by linarith, hu1⟩).mono_left
      (nhdsWithin_mono _ fun v hv => ⟨h0.le.trans hv.1, hv.2.le.trans hu1⟩)
  have : (𝓝[Set.Ico d u] u).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT hdu]; infer_instance
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact key v hv.1 (hv.2.trans_eq h)

lemma klBin_lt_of_lt_cutoff (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu : d ≤ u) (huz : u < cutoff d c) :
    ENNReal.ofReal (klBin u d) < c := by
  have hz1 := cutoff_le_one (c := c) h0 h1
  have hz : d ≤ cutoff d c := hu.trans huz.le
  have h := strictMonoOn_klBin h0 h1 ⟨hu, huz.le.trans hz1⟩ ⟨hz, hz1⟩ huz
  refine lt_of_lt_of_le ?_ (klBin_le_of_le_cutoff h0 h1 hz le_rfl)
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (klBin_nonneg h0 h1 (h0.le.trans hu) (huz.le.trans hz1))).2 h

lemma lt_klBin_of_cutoff_lt (h0 : 0 < d) (h1 : d < 1) {u : ℝ} (hu : cutoff d c < u) (hu1 : u ≤ 1) :
    c < ENNReal.ofReal (klBin u d) := by
  by_contra! h
  exact (le_csSup (bddAbove_cutoff d c) ⟨(le_cutoff h0 h1).trans hu.le, hu1, h⟩).not_gt hu

lemma cutoff_klBin (h0 : 0 < d) (h1 : d < 1) {q : ℝ} (hq : d ≤ q) (hq1 : q ≤ 1) :
    cutoff d (ENNReal.ofReal (klBin q d)) = q := by
  refine le_antisymm (csSup_le ⟨d, le_rfl, h1.le, by rw [klBin_self h0 h1]; simp⟩ ?_)
    (le_csSup (bddAbove_cutoff _ _) ⟨hq, hq1, le_rfl⟩)
  rintro u ⟨hu, hu1, h⟩
  by_contra! hlt
  have h2 := strictMonoOn_klBin h0 h1 ⟨hq, hq1⟩ ⟨hu, hu1⟩ hlt
  exact h.not_gt ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
    (klBin_nonneg h0 h1 (h0.le.trans hq) hq1)).2 h2)

lemma cutoff_zero (h0 : 0 < d) (h1 : d < 1) : cutoff d 0 = d := by
  have h := cutoff_klBin h0 h1 (q := d) le_rfl h1.le
  rwa [klBin_self h0 h1, ENNReal.ofReal_zero] at h

lemma exponent_eq_zero {a : ℕ → ℝ} {α : ℝ} (ha : Levels a α c) (hα : 0 < α) : c = 0 := by
  have h1 : Tendsto (fun n : ℕ => -Real.log (a n) / n) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log hα.ne').tendsto.comp ha.2.2.2.1).neg
    exact this.div_atTop tendsto_natCast_atTop_atTop
  have h2 := (ENNReal.continuous_ofReal.tendsto _).comp h1
  rw [ENNReal.ofReal_zero] at h2
  exact tendsto_nhds_unique ha.2.2.2.2 h2

lemma level_eq_zero_of_lt_cutoff (h0 : 0 < d) (h1 : d < 1) {a : ℕ → ℝ} {α : ℝ} (ha : Levels a α c)
    (hz : d < cutoff d c) : α = 0 := by
  by_contra h
  have h2 := exponent_eq_zero ha (lt_of_le_of_ne ha.2.1 (Ne.symm h))
  rw [h2, cutoff_zero h0 h1] at hz
  exact hz.false


end

end OnePriceHistoryVersusEveryRisk
