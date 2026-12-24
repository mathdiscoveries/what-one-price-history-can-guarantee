/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Threshold

/-!
# At most three frequencies

On each of the cells `{0}`, `(0,z]` and `(z,1]` the mass of a measure is moved to its mean on the cell.
This keeps the mean and the cost and does not decrease the entropy integral. The minimum is then taken
over a compact set of five parameters.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {det : Bool} {α z q H : ℝ} {ν : Measure ℝ}

/-- For a set `A ⊆ (l,r]` with `0 ≤ l < r ≤ 1` there is a point `m ∈ (l,r]` such that moving the mass
of `A` to `m` keeps the first moment and does not decrease the entropy integral. -/
lemma cell_mean [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) {A : Set ℝ}
    (hA : MeasurableSet A) {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r ≤ 1) (hAs : A ⊆ Set.Ioc l r) :
    ∃ m, l < m ∧ m ≤ r ∧ ∫ u in A, u ∂ν = ν.real A * m ∧
      ∫ u in A, Real.binEntropy u ∂ν ≤ ν.real A * Real.binEntropy m := by
  rcases (measureReal_nonneg (μ := ν) (s := A)).eq_or_lt with h0 | hw
  · have h0' : ν A = 0 := (measureReal_eq_zero_iff).1 h0.symm
    exact ⟨r, hlr, le_rfl, by rw [setIntegral_measure_zero _ h0', ← h0, zero_mul],
      by rw [setIntegral_measure_zero _ h0', ← h0, zero_mul]⟩
  have ii : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f A ν := fun f hf =>
    (integrable_of_continuous hν hf).integrableOn
  have hconst : ∀ b s : ℝ, ∫ u in A, (b + s * u) ∂ν = ν.real A * b + s * ∫ u in A, u ∂ν := by
    intro b s
    rw [integral_add (ii _ continuous_const) (ii _ (by fun_prop)), integral_const_mul]
    simp
  let m := (∫ u in A, u ∂ν) / ν.real A
  have hm : ∫ u in A, u ∂ν = ν.real A * m := by simp only [m]; field_simp
  have hml : l < m := by
    have h1 : 0 < ∫ u in A, (-l + 1 * u) ∂ν := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae _ (ii _ (by fun_prop))]
      · have : Function.support (fun u : ℝ => -l + 1 * u) ∩ A = A := by
          refine Set.inter_eq_right.2 fun u hu => ?_
          have := (hAs hu).1
          simp only [Function.mem_support]; linarith
        rw [this]
        exact pos_iff_ne_zero.2 fun h => by simp [measureReal_def, h] at hw
      · filter_upwards [ae_restrict_mem hA] with u hu
        have := (hAs hu).1
        simp only [Pi.zero_apply]; linarith
    rw [hconst, hm] at h1
    nlinarith
  have hmr : m ≤ r := by
    have h1 : ∫ u in A, (0 + 1 * u) ∂ν ≤ ∫ u in A, (r + 0 * u) ∂ν :=
      setIntegral_mono_on (ii _ (by fun_prop)) (ii _ (by fun_prop)) hA fun u hu => by
        linarith [(hAs hu).2]
    rw [hconst, hconst, hm] at h1
    nlinarith
  have hbd : ∀ v, 0 < v → v < 1 →
      ∫ u in A, Real.binEntropy u ∂ν ≤ ν.real A * (intercept v + entropySlope v * m) := by
    intro v hv0 hv1
    have h1 : ∫ u in A, Real.binEntropy u ∂ν ≤ ∫ u in A, (intercept v + entropySlope v * u) ∂ν :=
      setIntegral_mono_on (ii _ (by fun_prop)) (ii _ (by fun_prop)) hA fun u hu =>
        binEntropy_le_tangent hv0 hv1 (hl.trans (hAs hu).1.le) ((hAs hu).2.trans hr)
    rw [hconst, hm] at h1
    linarith
  refine ⟨m, hml, hmr, hm, ?_⟩
  rcases (hmr.trans hr).lt_or_eq with hm1 | hm1
  · have := hbd m (hl.trans_lt hml) hm1
    rwa [← binEntropy_eq_intercept] at this
  · have ht : Tendsto (fun v => ν.real A * (-Real.log v)) (𝓝[<] 1) (𝓝 (ν.real A * (-Real.log 1))) :=
      (((Real.continuousAt_log one_ne_zero).tendsto.neg).const_mul _).mono_left nhdsWithin_le_nhds
    rw [hm1, Real.binEntropy_one]
    rw [Real.log_one, neg_zero] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
    have := hbd v hv.1 hv.2
    rw [hm1] at this
    refine this.trans (le_of_eq ?_)
    unfold intercept entropySlope; ring

/-- The integral over `[0,1]` as a sum over the cells `{0}`, `(0,z]` and `(z,1]`. -/
lemma integral_cells [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {f : ℝ → ℝ} (hf : Integrable f ν) :
    ∫ u, f u ∂ν = ν.real {0} * f 0 + ∫ u in Set.Ioc 0 z, f u ∂ν + ∫ u in Set.Ioc z 1, f u ∂ν := by
  have h1 : ∫ u, f u ∂ν = ∫ u in Set.Icc 0 1, f u ∂ν := by
    rw [Measure.restrict_eq_self_of_ae_mem (ae_mem_Icc hν)]
  have e1 : Set.Icc (0 : ℝ) 1 = ({0} ∪ Set.Ioc 0 z) ∪ Set.Ioc z 1 := by
    rw [Set.union_assoc, Set.Ioc_union_Ioc_eq_Ioc hz0 hz1, Set.singleton_union,
      Set.Ioc_insert_left zero_le_one]
  have d1 : Disjoint ({0} ∪ Set.Ioc 0 z) (Set.Ioc z 1) := by
    rw [Set.disjoint_left]
    rintro u (hu | hu) hu2
    · rw [Set.mem_singleton_iff.1 hu] at hu2; exact hu2.1.not_ge hz0
    · exact hu2.1.not_ge hu.2
  have d2 : Disjoint ({0} : Set ℝ) (Set.Ioc 0 z) := by simp
  rw [h1, e1, setIntegral_union d1 measurableSet_Ioc hf.integrableOn hf.integrableOn,
    setIntegral_union d2 measurableSet_Ioc hf.integrableOn hf.integrableOn, integral_singleton,
    smul_eq_mul]

lemma mass_cells [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ν.real {0} + ν.real (Set.Ioc 0 z) + ν.real (Set.Ioc z 1) = 1 := by
  have h := integral_cells hν hz0 hz1 (integrable_const (μ := ν) (1 : ℝ))
  simpa using h.symm

/-- The cost of a measure on `[0,1]` through the masses of the three cells. -/
lemma integral_cost_cells [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∫ u, cost det α z u ∂ν = ν.real {0} * cost det α z 0 + ν.real (Set.Ioc 0 z) * α +
      ν.real (Set.Ioc z 1) := by
  rw [integral_cells hν hz0 hz1 (integrable_cost hα0 hα1)]
  have e1 : ∫ u in Set.Ioc 0 z, cost det α z u ∂ν = ∫ u in Set.Ioc 0 z, α ∂ν :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      simp [cost, hu.2.not_gt, hu.1.ne']
  have e2 : ∫ u in Set.Ioc z 1, cost det α z u ∂ν = ∫ u in Set.Ioc z 1, (1 : ℝ) ∂ν :=
    setIntegral_congr_fun measurableSet_Ioc fun u hu => by simp [cost, hu.1]
  rw [e1, e2]
  simp

/-- Every measure in `ℱ(q,H)` can be replaced by one with atoms only at `0`, at some `u₁ ∈ (0,z]` and,
if its weight is not zero, at some `u₂ ∈ (z,1]`, without changing the masses of the three cells. -/
lemma exists_three_points (hz0 : 0 < z) (hz1 : z ≤ 1) (hν : Feasible q H ν) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ ≤ z ∧ z ≤ u₂ ∧ u₂ ≤ 1 ∧ (ν.real (Set.Ioc z 1) = 0 ∨ z < u₂) ∧
      ν.real (Set.Ioc 0 z) * u₁ + ν.real (Set.Ioc z 1) * u₂ = q ∧
      H ≤ ν.real (Set.Ioc 0 z) * Real.binEntropy u₁ + ν.real (Set.Ioc z 1) * Real.binEntropy u₂ := by
  obtain ⟨hp, hs, hm, hH⟩ := hν
  obtain ⟨u₁, h1, h2, h3, h4⟩ := cell_mean hs measurableSet_Ioc le_rfl hz0 hz1
    (subset_refl (Set.Ioc 0 z))
  have h5 : ∃ u₂, z ≤ u₂ ∧ u₂ ≤ 1 ∧ (ν.real (Set.Ioc z 1) = 0 ∨ z < u₂) ∧
      ∫ u in Set.Ioc z 1, u ∂ν = ν.real (Set.Ioc z 1) * u₂ ∧
      ∫ u in Set.Ioc z 1, Real.binEntropy u ∂ν ≤ ν.real (Set.Ioc z 1) * Real.binEntropy u₂ := by
    rcases hz1.eq_or_lt with rfl | hz1
    · exact ⟨1, le_rfl, le_rfl, by simp⟩
    · obtain ⟨u₂, k1, k2, k3, k4⟩ := cell_mean hs measurableSet_Ioc hz0.le hz1 le_rfl
        (subset_refl (Set.Ioc z 1))
      exact ⟨u₂, k1.le, k2, Or.inr k1, k3, k4⟩
  obtain ⟨u₂, k1, k2, k3, k4, k5⟩ := h5
  have e1 := integral_cells hs hz0.le hz1 (integrable_of_continuous hs continuous_id)
  have e2 := integral_cells hs hz0.le hz1 (integrable_of_continuous hs Real.binEntropy_continuous)
  simp only [id, mul_zero, Real.binEntropy_zero, zero_add] at e1 e2
  exact ⟨u₁, u₂, h1, h2, k1, k2, k3, by rw [← h3, ← k4, ← e1, hm], by linarith⟩

/-- At most three frequencies suffice: the minimum over `ℱ(q,H)` is attained by a mixture of `0`, some
`u₁ ∈ (0,z]` and some `u₂`, with `u₂ ∈ (z,1]` unless its weight is zero. -/
theorem three_frequencies_suffice_proof (det : Bool) (α z q H : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    ∃ w₀ w₁ w₂ u₁ u₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      0 < u₁ ∧ u₁ ≤ z ∧ 0 ≤ u₂ ∧ u₂ ≤ 1 ∧ (w₂ = 0 ∨ z < u₂) ∧
      IsMinimizer det α z q H (pointMix w₀ w₁ w₂ 0 u₁ u₂) := by
  let K : Set (ℝ × ℝ × ℝ × ℝ × ℝ) := {p | p ∈ Set.Icc 0 1 ∧ p.1 + p.2.1 + p.2.2.1 = 1 ∧
    p.2.2.2.1 ≤ z ∧ z ≤ p.2.2.2.2 ∧ p.2.1 * p.2.2.2.1 + p.2.2.1 * p.2.2.2.2 = q ∧
    H ≤ p.2.1 * Real.binEntropy p.2.2.2.1 + p.2.2.1 * Real.binEntropy p.2.2.2.2}
  let A : ℝ × ℝ × ℝ × ℝ × ℝ → ℝ := fun p => p.1 * cost det α z 0 + p.2.1 * α + p.2.2.1
  have hbin := Real.binEntropy_continuous
  have hKc : IsCompact K := by
    have c1 : IsClosed {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2.1 = 1} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have c2 : IsClosed {p : ℝ × ℝ × ℝ × ℝ × ℝ | p.2.2.2.1 ≤ z} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c3 : IsClosed {p : ℝ × ℝ × ℝ × ℝ × ℝ | z ≤ p.2.2.2.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    have c4 : IsClosed {p : ℝ × ℝ × ℝ × ℝ × ℝ |
        p.2.1 * p.2.2.2.1 + p.2.2.1 * p.2.2.2.2 = q} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have c5 : IsClosed {p : ℝ × ℝ × ℝ × ℝ × ℝ |
        H ≤ p.2.1 * Real.binEntropy p.2.2.2.1 + p.2.2.1 * Real.binEntropy p.2.2.2.2} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact isCompact_Icc.of_isClosed_subset
      (isClosed_Icc.inter (c1.inter (c2.inter (c3.inter (c4.inter c5))))) fun p hp => hp.1
  have hK : ∀ ν, Feasible q H ν → ∃ p ∈ K, 0 < p.2.2.2.1 ∧ (p.2.2.1 = 0 ∨ z < p.2.2.2.2) ∧
      A p = ∫ u, cost det α z u ∂ν := by
    intro ν hν
    obtain ⟨u₁, u₂, h1, h2, h3, h4, h5, h6, h7⟩ := exists_three_points hz0 hz1 hν
    have hp := hν.1
    refine ⟨(ν.real {0}, ν.real (Set.Ioc 0 z), ν.real (Set.Ioc z 1), u₁, u₂),
      ⟨⟨⟨measureReal_nonneg, measureReal_nonneg, measureReal_nonneg, h1.le, hz0.le.trans h3⟩,
        ⟨measureReal_le_one, measureReal_le_one, measureReal_le_one, h2.trans hz1, h4⟩⟩,
        mass_cells hν.2.1 hz0.le hz1, h2, h3, h6, h7⟩, h1, h5, ?_⟩
    exact (integral_cost_cells hν.2.1 hα0 hα1.le hz0.le hz1).symm
  have hcu : ∀ u, u ≤ z → cost det α z u ≤ α := by
    intro u hu
    unfold cost; split_ifs with c1
    · exact absurd c1 hu.not_gt
    · exact hα0
    · exact le_rfl
  have hfeas : ∀ p ∈ K, Feasible q H (pointMix p.1 p.2.1 p.2.2.1 0 p.2.2.2.1 p.2.2.2.2) := by
    rintro ⟨w₀, w₁, w₂, u₁, u₂⟩ ⟨⟨⟨a0, a1, a2, a3, a4⟩, ⟨b0, b1, b2, b3, b4⟩⟩, hs, h1, h2, h3, h4⟩
    exact feasible_pointMix a0 a1 a2 hs (by simp) ⟨a3, b3⟩ ⟨a4, b4⟩ (by simpa using h3)
      (by simpa using h4)
  obtain ⟨p₀, hp₀, -⟩ := hK _ (feasible_dirac hq0.le hq1.le hH1)
  obtain ⟨p, hp, hpmin⟩ := hKc.exists_isMinOn ⟨p₀, hp₀⟩
    (f := A) (by fun_prop)
  obtain ⟨p', hp', hu, hw, hA⟩ := hK _ (hfeas p hp)
  have hle : A p' ≤ A p := by
    rw [hA]
    obtain ⟨⟨⟨a0, a1, a2, a3, a4⟩, -⟩, -, h1, -⟩ := hp
    simp only [Prod.fst_zero, Prod.snd_zero] at a0 a1 a2
    rw [integral_pointMix a0 a1 a2]
    have h3 := mul_le_mul_of_nonneg_left (hcu _ h1) a1
    have h4 := mul_le_mul_of_nonneg_left (cost_le_one (det := det) (z := z) hα1.le p.2.2.2.2) a2
    simp only [A]
    linarith
  have hf' := hfeas p' hp'
  have hval : ∫ u, cost det α z u ∂(pointMix p'.1 p'.2.1 p'.2.2.1 0 p'.2.2.2.1 p'.2.2.2.2) = A p' := by
    obtain ⟨⟨⟨a0, a1, a2, a3, a4⟩, -⟩, -, h1, -⟩ := hp'
    simp only [Prod.fst_zero, Prod.snd_zero] at a0 a1 a2
    rw [integral_pointMix a0 a1 a2]
    have e1 : cost det α z p'.2.2.2.1 = α := by simp [cost, h1.not_gt, hu.ne']
    have e2 : p'.2.2.1 * cost det α z p'.2.2.2.2 = p'.2.2.1 := by
      rcases hw with hw | hw
      · rw [hw, zero_mul]
      · simp [cost, hw]
    rw [e1, e2]
  obtain ⟨⟨⟨a0, a1, a2, a3, a4⟩, ⟨-, -, -, -, b4⟩⟩, hs, h1, -⟩ := hp'
  refine ⟨p'.1, p'.2.1, p'.2.2.1, p'.2.2.2.1, p'.2.2.2.2, a0, a1, a2, hs, hu, h1, a4, b4, hw, hf',
    le_antisymm ?_ (mixValue_le hα0 hf')⟩
  refine le_mixValue hq0.le hq1.le hH1 fun ν hν => ?_
  obtain ⟨p₁, hp₁, -, -, hA₁⟩ := hK ν hν
  rw [hval, ← hA₁]
  exact hle.trans (hpmin hp₁)

end

end OnePriceHistoryVersusEveryRisk
