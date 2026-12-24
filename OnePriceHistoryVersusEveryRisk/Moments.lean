/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Divergence

/-!
# The moment problem and its lower envelope
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {det : Bool} {α z q H : ℝ} {ν : Measure ℝ}

lemma cost_nonneg (h0 : 0 ≤ α) (u : ℝ) : 0 ≤ cost det α z u := by
  unfold cost; split_ifs <;> linarith

lemma cost_le_one (h1 : α ≤ 1) (u : ℝ) : cost det α z u ≤ 1 := by
  unfold cost; split_ifs <;> linarith

lemma measurable_cost : Measurable (cost det α z) := by
  unfold cost
  refine Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite ?_ measurable_const
    measurable_const)
  by_cases h : det = true
  · simp [h]
  · simp [h]

lemma integrable_cost [IsFiniteMeasure ν] (h0 : 0 ≤ α) (h1 : α ≤ 1) : Integrable (cost det α z) ν := by
  refine Integrable.of_bound measurable_cost.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
  rw [Real.norm_of_nonneg (cost_nonneg h0 u)]
  exact cost_le_one h1 u

lemma feasible_dirac (h0 : 0 ≤ q) (h1 : q ≤ 1) (hH : H ≤ Real.binEntropy q) :
    Feasible q H (Measure.dirac q) := by
  refine ⟨inferInstance, ?_, by simp, by simpa using hH⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  simp [h0, h1]

lemma mixValue_le (h0 : 0 ≤ α) (hν : Feasible q H ν) :
    mixValue det α z q H ≤ ∫ u, cost det α z u ∂ν := by
  exact csInf_le ⟨0, by rintro r ⟨ν, -, rfl⟩; exact integral_nonneg (cost_nonneg h0)⟩ ⟨ν, hν, rfl⟩

lemma mixValue_nonneg (h0 : 0 ≤ α) : 0 ≤ mixValue det α z q H := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨ν, -, rfl⟩
  exact integral_nonneg (cost_nonneg h0)

lemma le_mixValue {b : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (hH : H ≤ Real.binEntropy q)
    (h : ∀ ν, Feasible q H ν → b ≤ ∫ u, cost det α z u ∂ν) : b ≤ mixValue det α z q H := by
  refine le_csInf ⟨_, _, feasible_dirac h0 h1 hH, rfl⟩ ?_
  rintro r ⟨ν, hν, rfl⟩
  exact h ν hν

lemma integral_pointMix {w₀ w₁ w₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂) (x₀ x₁ x₂ : ℝ)
    (f : ℝ → ℝ) : ∫ u, f u ∂(pointMix w₀ w₁ w₂ x₀ x₁ x₂) = w₀ * f x₀ + w₁ * f x₁ + w₂ * f x₂ := by
  have hi : ∀ (w x : ℝ), Integrable f (ENNReal.ofReal w • Measure.dirac x) := fun w x =>
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [pointMix, integral_add_measure ((hi _ _).add_measure (hi _ _)) (hi _ _),
    integral_add_measure (hi _ _) (hi _ _)]
  simp [integral_smul_measure, h0, h1, h2]

/-- A probability measure on `[0,1]` is supported there almost everywhere. -/
lemma ae_mem_Icc (hν : ν (Set.Icc 0 1)ᶜ = 0) : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_iff]; exact hν

lemma integrable_of_continuous [IsFiniteMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0 : ℝ) 1)
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((ae_mem_Icc hν).mono fun u hu => hC u hu)

/-- A dual certificate, inequality (14): if `a + b x + λ h(x) ≤ f_s(x)` on `[0,1]` with `λ ≥ 0`,
then `a + b q + λ H` is a lower bound for the cost of every measure in `ℱ(q,H)`. -/
lemma certificate_le (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hν : Feasible q H ν) {a b l : ℝ} (hl : 0 ≤ l)
    (h : ∀ x, 0 ≤ x → x ≤ 1 → a + b * x + l * Real.binEntropy x ≤ cost det α z x) :
    a + b * q + l * H ≤ ∫ u, cost det α z u ∂ν := by
  obtain ⟨hp, hs, hm, hH⟩ := hν
  have i1 : Integrable (fun u => a + b * u) ν := integrable_of_continuous hs (by fun_prop)
  have i2 : Integrable (fun u => l * Real.binEntropy u) ν :=
    integrable_of_continuous hs (by fun_prop)
  have i3 : Integrable (fun u : ℝ => b * u) ν := integrable_of_continuous hs (by fun_prop)
  have h1 : ∫ u, (a + b * u + l * Real.binEntropy u) ∂ν ≤ ∫ u, cost det α z u ∂ν :=
    integral_mono_ae (i1.add i2) (integrable_cost hα0 hα1)
      ((ae_mem_Icc hs).mono fun u hu => h u hu.1 hu.2)
  rw [integral_add i1 i2, integral_add (integrable_const _) i3, integral_const_mul,
    integral_const_mul, hm] at h1
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1
  nlinarith

/-- A mixture of three points of `[0,1]` lies in `ℱ(q,H)` if its mean is `q` and its entropy integral
is at least `H`. -/
lemma feasible_pointMix {w₀ w₁ w₂ x₀ x₁ x₂ : ℝ} (h0 : 0 ≤ w₀) (h1 : 0 ≤ w₁) (h2 : 0 ≤ w₂)
    (hs : w₀ + w₁ + w₂ = 1) (hx0 : x₀ ∈ Set.Icc (0 : ℝ) 1) (hx1 : x₁ ∈ Set.Icc (0 : ℝ) 1)
    (hx2 : x₂ ∈ Set.Icc (0 : ℝ) 1) (hq : w₀ * x₀ + w₁ * x₁ + w₂ * x₂ = q)
    (hH : H ≤ w₀ * Real.binEntropy x₀ + w₁ * Real.binEntropy x₁ + w₂ * Real.binEntropy x₂) :
    Feasible q H (pointMix w₀ w₁ w₂ x₀ x₁ x₂) := by
  refine ⟨⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [pointMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 h1, ← ENNReal.ofReal_add (by positivity) h2, hs, ENNReal.ofReal_one]
  · have : ∀ x ∈ Set.Icc (0 : ℝ) 1, Measure.dirac x (Set.Icc (0 : ℝ) 1)ᶜ = 0 := fun x hx => by
      rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
      simp [hx.1, hx.2]
    simp [pointMix, this _ hx0, this _ hx1, this _ hx2]
  · rw [integral_pointMix h0 h1 h2 _ _ _ fun u => u, hq]
  · rwa [integral_pointMix h0 h1 h2]

/-- Attainment of a dual certificate. -/
lemma mixValue_eq_of_certificate (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hH1 : H ≤ Real.binEntropy q) (hν : Feasible q H ν) {a b l : ℝ} (hl : 0 ≤ l)
    (h : ∀ x, 0 ≤ x → x ≤ 1 → a + b * x + l * Real.binEntropy x ≤ cost det α z x)
    (he : ∫ u, cost det α z u ∂ν ≤ a + b * q + l * H) :
    ∫ u, cost det α z u ∂ν = mixValue det α z q H :=
  le_antisymm (he.trans (le_mixValue hq0 hq1 hH1 fun _ hν' => certificate_le hα0 hα1 hν' hl h))
    (mixValue_le hα0 hν)

/-- The formula `G_s` is a lower bound for the cost of every probability measure on `[0,1]` in terms of
its mean. -/
lemma rateValue_le_integral_cost (hα0 : 0 ≤ α) (hα1 : α < 1) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hz : z = 1 → α = 0) [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) :
    rateValue det α z (∫ u, u ∂ν) ≤ ∫ u, cost det α z u ∂ν := by
  have _ := hz
  have hm0 : 0 ≤ ∫ u, u ∂ν := integral_nonneg_of_ae ((ae_mem_Icc hν).mono fun u hu => hu.1)
  have hm1 : ∫ u, u ∂ν ≤ 1 := by
    have := integral_mono_ae (integrable_of_continuous hν continuous_id) (integrable_const (1 : ℝ))
      ((ae_mem_Icc hν).mono fun u hu => hu.2)
    simpa using this
  have hf : Feasible (∫ u, u ∂ν) 0 ν := ⟨inferInstance, hν, rfl,
    integral_nonneg_of_ae ((ae_mem_Icc hν).mono fun u hu => Real.binEntropy_nonneg hu.1 hu.2)⟩
  generalize (∫ u, u ∂ν) = m at *
  have key : ∀ a b : ℝ, (∀ x, 0 ≤ x → x ≤ 1 → a + b * x ≤ cost det α z x) →
      a + b * m ≤ ∫ u, cost det α z u ∂ν := by
    intro a b h
    have := certificate_le (det := det) (z := z) hα0 hα1.le hf (a := a) (b := b) (l := 0) le_rfl
      fun x hx0 hx1 => by simpa using h x hx0 hx1
    simpa using this
  unfold rateValue
  split_ifs with h1 h2
  · refine le_trans (by linarith) (key 0 1 fun x hx0 hx1 => ?_)
    unfold cost; split_ifs with c1 c2
    · linarith
    · linarith [c2.2]
    · push Not at c1; linarith [h1.2]
  · have hαz : α < z := by
      by_contra! h; exact h1 ⟨h2.1, h⟩
    refine le_trans (le_of_eq (by ring)) (key 0 (α / z) fun x hx0 hx1 => ?_)
    have e : 0 + α / z * x = α * (x / z) := by ring
    have e2 : x / z * z = x := div_mul_cancel₀ _ hz0.ne'
    have e3 : 0 ≤ x / z := by positivity
    rw [e]
    unfold cost; split_ifs with c1 c2
    · have : α * (x / z) ≤ z * (x / z) := mul_le_mul_of_nonneg_right hαz.le e3
      linarith
    · simp [c2.2]
    · push Not at c1
      have : x / z ≤ 1 := (div_le_one hz0).2 c1
      nlinarith
  · rcases le_or_gt m z with hmz | hmz
    · have hdet : ¬ det = true := fun h => h2 ⟨h, hmz⟩
      rw [max_eq_right (by linarith)]
      refine le_trans (le_of_eq (by ring)) (key α 0 fun x hx0 hx1 => ?_)
      unfold cost; split_ifs with c1 c2
      · linarith
      · exact absurd c2.1 hdet
      · linarith
    · have hz1' : 0 < 1 - z := by linarith
      rw [max_eq_left (by linarith)]
      refine le_trans (le_of_eq (by ring))
        (key (α - (1 - α) * z / (1 - z)) ((1 - α) / (1 - z)) fun x hx0 hx1 => ?_)
      have e : α - (1 - α) * z / (1 - z) + (1 - α) / (1 - z) * x =
          α + (1 - α) * ((x - z) / (1 - z)) := by ring
      rw [e]
      unfold cost; split_ifs with c1 c2
      · have : (x - z) / (1 - z) ≤ 1 := (div_le_one hz1').2 (by linarith)
        nlinarith
      · have hαz : α < z := by
          by_contra! h; exact h1 ⟨c2.1, h⟩
        rw [c2.2]
        have : (0 - z) / (1 - z) * (1 - z) = 0 - z := div_mul_cancel₀ _ hz1'.ne'
        have h3 : (0 - z) / (1 - z) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hz1'.le
        nlinarith
      · have h3 : (x - z) / (1 - z) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hz1'.le
        nlinarith

/-- At entropy rate zero the value is `G_s(q)`. -/
lemma mixValue_zero_entropy (hα0 : 0 ≤ α) (hα1 : α < 1) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hz : z = 1 → α = 0) (hq0 : 0 < q) (hq1 : q < 1) :
    mixValue det α z q 0 = rateValue det α z q := by
  refine le_antisymm ?_ (le_mixValue hq0.le hq1.le (Real.binEntropy_nonneg hq0.le hq1.le)
    fun ν hν => ?_)
  swap
  · obtain ⟨hp, hs, hm, -⟩ := hν
    rw [← hm]
    exact rateValue_le_integral_cost hα0 hα1 hz0 hz1 hz hs
  have hhz := Real.binEntropy_nonneg hz0.le hz1
  have m0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have m1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by simp
  have mz : z ∈ Set.Icc (0 : ℝ) 1 := ⟨hz0.le, hz1⟩
  have c0 : ∀ h : det = true, cost det α z 0 = 0 := fun h => by simp [cost, h, hz0.le]
  have cz : cost det α z z = α := by simp [cost, hz0.ne']
  unfold rateValue
  split_ifs with h1 h2
  · have hf : Feasible q 0 (pointMix (1 - q) q 0 0 1 0) :=
      feasible_pointMix (by linarith) hq0.le le_rfl (by ring) m0 m1 m0 (by ring) (by simp)
    refine (mixValue_le hα0 hf).trans (le_of_eq ?_)
    rw [integral_pointMix (by linarith) hq0.le le_rfl, c0 h1.1]
    have : cost det α z 1 = 1 := by simp [cost, h1.2.trans_lt hα1]
    rw [this]; ring
  · have hqz : q / z ≤ 1 := (div_le_one hz0).2 h2.2
    have hqz0 : 0 ≤ q / z := by positivity
    have hf : Feasible q 0 (pointMix (1 - q / z) (q / z) 0 0 z 0) :=
      feasible_pointMix (by linarith) hqz0 le_rfl (by ring) m0 mz m0 (by field_simp; ring)
        (by simp only [Real.binEntropy_zero]; nlinarith [mul_nonneg hqz0 hhz])
    refine (mixValue_le hα0 hf).trans (le_of_eq ?_)
    rw [integral_pointMix (by linarith) hqz0 le_rfl, c0 h2.1, cz]
    ring
  · rcases le_or_gt q z with hqz | hqz
    · have hdet : ¬ det = true := fun h => h2 ⟨h, hqz⟩
      refine (mixValue_le hα0 (feasible_dirac hq0.le hq1.le
        (Real.binEntropy_nonneg hq0.le hq1.le))).trans (le_of_eq ?_)
      rw [integral_dirac, max_eq_right (by linarith)]
      simp [cost, hqz.not_gt, hdet]
    · have hz1' : 0 < 1 - z := by linarith
      have w0 : 0 ≤ (q - z) / (1 - z) := div_nonneg (by linarith) hz1'.le
      have w1 : (q - z) / (1 - z) ≤ 1 := (div_le_one hz1').2 (by linarith)
      have hf : Feasible q 0 (pointMix (1 - (q - z) / (1 - z)) ((q - z) / (1 - z)) 0 z 1 0) :=
        feasible_pointMix (by linarith) w0 le_rfl (by ring) mz m1 m0 (by field_simp; ring)
          (by simp only [Real.binEntropy_zero, Real.binEntropy_one]
              nlinarith [mul_nonneg (sub_nonneg.2 w1) hhz])
      refine (mixValue_le hα0 hf).trans (le_of_eq ?_)
      have : cost det α z 1 = 1 := by simp [cost, hqz.trans hq1]
      rw [integral_pointMix (by linarith) w0 le_rfl, cz, this, max_eq_left (by linarith)]
      ring

lemma monotoneOn_rateValue (hα0 : 0 ≤ α) (hα1 : α < 1) (hz0 : 0 < z) (hz1 : z ≤ 1) :
    MonotoneOn (rateValue det α z) (Set.Icc 0 1) := by
  intro p hp p' hp' hpp
  have hfr : ∀ x : ℝ, 0 ≤ max (x - z) 0 / (1 - z) := fun x =>
    div_nonneg (le_max_right _ _) (by linarith)
  unfold rateValue
  by_cases h1 : det = true ∧ z ≤ α
  · simpa [h1] using hpp
  simp only [h1, ite_false]
  have hmono : α + (1 - α) * (max (p - z) 0 / (1 - z)) ≤
      α + (1 - α) * (max (p' - z) 0 / (1 - z)) := by
    have h : max (p - z) 0 / (1 - z) ≤ max (p' - z) 0 / (1 - z) := by
      have h0 : 0 ≤ 1 - z := by linarith
      gcongr
    have := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ 1 - α)
    linarith
  split_ifs with c1 c2 c2
  · gcongr
  · have h2 : α * p / z ≤ α := by
      rw [div_le_iff₀ hz0]; exact mul_le_mul_of_nonneg_left c1.2 hα0
    have := mul_nonneg (by linarith : 0 ≤ 1 - α) (hfr p')
    linarith
  · exact absurd ⟨c2.1, hpp.trans c2.2⟩ c1
  · exact hmono

lemma continuousOn_rateValue (hα0 : 0 ≤ α) (hα1 : α < 1) (hz0 : 0 < z) (hz1 : z ≤ 1)
    (hz : z = 1 → α = 0) : ContinuousOn (rateValue det α z) (Set.Icc 0 1) := by
  refine Continuous.continuousOn ?_
  unfold rateValue
  by_cases h1 : det = true ∧ z ≤ α
  · simpa [h1] using continuous_id'
  by_cases h2 : det = true
  · simp only [h2, true_and] at h1 ⊢
    simp only [h1, ite_false]
    refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun p hp => ?_
    simp [hp, hz0.ne']
  · simp only [h2, false_and, ite_false, Bool.false_eq_true]
    fun_prop


end

end OnePriceHistoryVersusEveryRisk
