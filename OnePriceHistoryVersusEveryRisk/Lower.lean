/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.PValue
public import OnePriceHistoryVersusEveryRisk.Upper
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Lower bounds on the power of the combined p-value

Along sources whose down-fraction laws converge weakly to `ν`, the limit inferior of the rejection
probability of the combined p-value is at least `∫ f_s dν`. Compactness turns this into a bound that
is uniform over a class of stationary laws.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ}

lemma rejectProb_nonneg (p : (Fin n → Bool) → ℝ → ℝ) (a : ℝ) (x : Fin n → Bool) :
    0 ≤ rejectProb p a x := measureReal_nonneg

instance isProbabilityMeasure_unif :
    IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩

lemma rejectProb_le_one (p : (Fin n → Bool) → ℝ → ℝ) (a : ℝ) (x : Fin n → Bool) :
    rejectProb p a x ≤ 1 := measureReal_le_one

lemma rejectProb_eq_one {p : (Fin n → Bool) → ℝ → ℝ} {a : ℝ} {x : Fin n → Bool}
    (h : ∀ t, p x t ≤ a) : rejectProb p a x = 1 := by
  simp [rejectProb, h]

lemma wgt_pos (n : ℕ) : 0 < wgt n := by unfold wgt; positivity

/-- The combined p-value is at most the binomial tail divided by its weight. -/
lemma comboP_le_tail (det : Bool) (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool) (t : ℝ) :
    comboP det d Q x t ≤ tailP d x / wgt n :=
  (min_le_right _ _).trans (min_le_left _ _)

/-- For large `n` the binomial tail forces rejection at every word whose down fraction exceeds the
cutoff `z` by a fixed amount. -/
lemma eventually_comboP_le (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ (Q : (Fin n → Bool) → ℝ) (x : Fin n → Bool),
      cutoff d c + δ ≤ (downCount x : ℝ) / n → ∀ t, comboP det d Q x t ≤ a n := by
  have hz := le_cutoff (c := c) h0 h1
  by_cases hz1 : cutoff d c + δ ≤ 1
  swap
  · filter_upwards with n Q x hx
    exact absurd (hx.trans (div_le_one_of_le₀ (by exact_mod_cast downCount_le x) (by positivity))) hz1
  have hc := lt_klBin_of_cutoff_lt (c := c) h0 h1 (lt_add_of_pos_right _ hδ) hz1
  set κ := klBin (cutoff d c + δ) d with hκ
  obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
  have hrκ : (r : ℝ) < κ := by
    have h := ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top |>.1 hr2
    simpa using h
  have hr1' : c < ENNReal.ofReal (r : ℝ) := by rwa [ENNReal.ofReal_coe_nnreal]
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 3) * Real.exp (-(n * (κ - r)))) atTop (𝓝 0) := by
    have hp : 0 < κ - r := by linarith
    have e1 : Tendsto (fun n : ℕ => (n : ℝ) * (κ - r)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hp
    have e2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp e1
    have e3 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp e1
    have e4 := (e2.const_mul (1 / (κ - r))).add (e3.const_mul 3)
    simp only [mul_zero, add_zero] at e4
    refine e4.congr fun n => ?_
    simp only [Function.comp, pow_one]
    field_simp
  filter_upwards [hlim.eventually_le_const one_pos, eventually_le_level ha hr1',
    eventually_ge_atTop 1] with n hn1 hn2 hn3 Q x hx t
  have hx1 : (downCount x : ℝ) / n ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast downCount_le x) (by positivity)
  have hmono : κ ≤ klBin ((downCount x : ℝ) / n) d :=
    (strictMonoOn_klBin h0 h1).monotoneOn ⟨by linarith, hz1⟩ ⟨by linarith, hx1⟩ hx
  refine (comboP_le_tail det Q x t).trans (le_trans ?_ hn2)
  have h3 := tailP_le_exp h0 h1 hn3 x (by linarith)
  have h4 : tailP d x ≤ Real.exp (-(n * κ)) := h3.trans (by gcongr)
  rw [wgt, div_div_eq_mul_div, div_one]
  calc tailP d x * ((n : ℝ) + 3) ≤ Real.exp (-(n * κ)) * ((n : ℝ) + 3) := by gcongr
    _ = (((n : ℝ) + 3) * Real.exp (-(n * (κ - r)))) * Real.exp (-(n * r)) := by
        rw [mul_assoc, ← Real.exp_add, mul_comm]; ring_nf
    _ ≤ 1 * Real.exp (-(n * r)) := by gcongr
    _ = _ := one_mul _

/-! ### Continuous test functions -/

/-- A continuous function that vanishes up to `z + 1/k` and increases to the indicator of
`(z, ∞)`. -/
def highFun (z : ℝ) (k : ℕ) (u : ℝ) : ℝ := min 1 (max 0 (k * (u - z) - 1))

/-- A continuous function that vanishes outside `(1/k, 1 - 1/k)` and tends to the indicator of
`(0,1)`. -/
def midFun (k : ℕ) (u : ℝ) : ℝ := min 1 (max 0 (min (k * u - 1) (k * (1 - u) - 1)))

/-- The weight given to the marker p-value: `midFun` for deterministic tests and `1` for randomized
ones, multiplied by `1 - highFun`. -/
def lowFun (det : Bool) (z : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  (if det = true then midFun k u else 1) * (1 - highFun z k u)

lemma continuous_highFun (z : ℝ) (k : ℕ) : Continuous (highFun z k) := by unfold highFun; fun_prop

lemma continuous_midFun (k : ℕ) : Continuous (midFun k) := by unfold midFun; fun_prop

lemma continuous_lowFun (det : Bool) (z : ℝ) (k : ℕ) : Continuous (lowFun det z k) := by
  have h1 := continuous_highFun z k
  have h2 := continuous_midFun k
  unfold lowFun
  split_ifs <;> fun_prop

lemma highFun_mem (z : ℝ) (k : ℕ) (u : ℝ) : 0 ≤ highFun z k u ∧ highFun z k u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma midFun_mem (k : ℕ) (u : ℝ) : 0 ≤ midFun k u ∧ midFun k u ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma lowFun_mem (det : Bool) (z : ℝ) (k : ℕ) (u : ℝ) :
    0 ≤ lowFun det z k u ∧ lowFun det z k u + highFun z k u ≤ 1 := by
  have h1 := highFun_mem z k u
  have h2 : 0 ≤ (if det = true then midFun k u else 1) ∧
      (if det = true then midFun k u else 1) ≤ 1 := by
    split_ifs
    · exact midFun_mem k u
    · exact ⟨zero_le_one, le_rfl⟩
  unfold lowFun
  constructor
  · exact mul_nonneg h2.1 (by linarith)
  · nlinarith

lemma tendsto_clamp {u : ℝ} (hu : 0 < u) :
    Tendsto (fun k : ℕ => min 1 (max 0 ((k : ℝ) * u - 1))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have : Tendsto (fun k : ℕ => (k : ℝ) * u) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const hu
  filter_upwards [this.eventually_ge_atTop 2] with k hk
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

/-- The combined lower bound function tends to the cost on `[0,1]`. If `z = 1`, this needs
`α = 0`. -/
lemma tendsto_lowFun (det : Bool) {α z u : ℝ} (hz : z = 1 → α = 0) (hz1 : z ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Tendsto (fun k => α * lowFun det z k u + highFun z k u) atTop (𝓝 (cost det α z u)) := by
  rcases lt_or_ge z u with h | h
  · rw [cost, ite_eq_left h]
    have hh : Tendsto (fun k => highFun z k u) atTop (𝓝 1) := tendsto_clamp (sub_pos.2 h)
    have hl : Tendsto (fun k => lowFun det z k u) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => (lowFun_mem det z k u).1)
        (fun k => (le_sub_iff_add_le.2 (lowFun_mem det z k u).2)) ?_
      simpa using hh.const_sub 1
    simpa using (hl.const_mul α).add hh
  · have hh : ∀ k, highFun z k u = 0 := by
      intro k
      unfold highFun
      rw [max_eq_left, min_eq_right zero_le_one]
      have : (k : ℝ) * (u - z) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      linarith
    rw [cost, ite_eq_right (not_lt.2 h)]
    simp only [lowFun, hh, sub_zero, mul_one, add_zero]
    cases det
    · simp
    · simp only [ite_true, true_and]
      rcases hu0.eq_or_lt with rfl | hu0
      · have : ∀ k, midFun k 0 = 0 := by
          intro k; unfold midFun
          rw [max_eq_left, min_eq_right zero_le_one]
          exact (min_le_left _ _).trans (by simp)
        simp [this]
      · rw [ite_eq_right hu0.ne']
        rcases hu1.eq_or_lt with rfl | hu1
        · have : α = 0 := hz (le_antisymm hz1 h)
          simp [this]
        · have h1 := (tendsto_clamp hu0).min (tendsto_clamp (sub_pos.2 hu1))
          have h2 : Tendsto (fun k => midFun k u) atTop (𝓝 1) := by
            simp only [min_self] at h1
            refine h1.congr fun k => ?_
            unfold midFun
            rw [max_min_distrib_left, ← inf_inf_distrib_left]
          simpa using h2.const_mul α

/-- For fixed `k` and `ε > 0`, for all large `n` and uniformly over the stationary laws and over the
word law in the likelihood p-value, the combined p-value rejects with probability at least the mean
of `α · lowFun + highFun` at `U_n`, minus `ε`. -/
lemma eventually_power_ge (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞}
    (ha : Levels a α c) {k : ℕ} (hk : 1 ≤ k) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (Q : (Fin n → Bool) → ℝ) (μ : Measure (ℕ → Bool)), IsProbabilityMeasure μ →
      MeasurePreserving shift μ μ →
      ∫ w, (α * lowFun det (cutoff d c) k (downFraction n w) +
          highFun (cutoff d c) k (downFraction n w)) ∂μ - ε ≤
        ∫ w, rejectProb (comboP det d Q) (a n) (firstMoves n w) ∂μ := by
  set z := cutoff d c with hz
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hsupp : det = true → ∃ δ : ℝ, 0 < δ ∧ ∀ u, u < δ ∨ 1 - δ < u → lowFun det z k u = 0 := by
    rintro rfl
    refine ⟨1 / k, by positivity, fun u hu => ?_⟩
    have : midFun k u = 0 := by
      unfold midFun
      rw [max_eq_left, min_eq_right zero_le_one]
      rcases hu with hu | hu
      · refine (min_le_left _ _).trans ?_
        rw [lt_div_iff₀ hk'] at hu; linarith
      · refine (min_le_right _ _).trans ?_
        have : 1 - u < 1 / k := by linarith
        rw [lt_div_iff₀ hk'] at this; linarith
    simp [lowFun, this]
  filter_upwards [window_average h0 h1 det ha.2.1 ha.2.2.1 ha.2.2.2.1 _ (continuous_lowFun det z k)
    (fun u => (lowFun_mem det z k u).1) hsupp hε,
    eventually_comboP_le h0 h1 det ha (δ := 1 / k) (by positivity)] with n hn1 hn2 Q μ hμ hs
  have h := hn1 Q μ hμ hs
  have hi : ∀ f : (Fin n → Bool) → ℝ, Integrable (fun w => f (firstMoves n w)) μ := by
    intro f
    have hf : Measurable fun w => f (firstMoves n w) :=
      (measurable_of_finite f).comp (measurable_firstMoves n)
    refine Integrable.of_bound hf.aestronglyMeasurable (∑ x, ‖f x‖) (ae_of_all _ fun w => ?_)
    exact Finset.single_le_sum (f := fun x => ‖f x‖) (fun x _ => norm_nonneg _) (Finset.mem_univ _)
  have i1 : Integrable (fun w => lowFun det z k (downFraction n w)) μ :=
    hi fun x => lowFun det z k ((downCount x : ℝ) / n)
  have i2 : Integrable (fun w => highFun z k (downFraction n w)) μ :=
    hi fun x => highFun z k ((downCount x : ℝ) / n)
  have i3 : Integrable (fun w => lowFun det z k (downFraction n w) *
      rejectProb (comboP det d Q) (a n) (firstMoves n w)) μ :=
    hi fun x => lowFun det z k ((downCount x : ℝ) / n) * rejectProb (comboP det d Q) (a n) x
  have i4 := hi fun x => rejectProb (comboP det d Q) (a n) x
  have e1 : ∫ w, (α * lowFun det z k (downFraction n w) + highFun z k (downFraction n w)) ∂μ =
      α * ∫ w, lowFun det z k (downFraction n w) ∂μ + ∫ w, highFun z k (downFraction n w) ∂μ := by
    rw [integral_add (i1.const_mul α) i2, integral_const_mul]
  have e2 : ∫ w, lowFun det z k (downFraction n w) *
        rejectProb (comboP det d Q) (a n) (firstMoves n w) ∂μ +
      ∫ w, highFun z k (downFraction n w) ∂μ ≤
        ∫ w, rejectProb (comboP det d Q) (a n) (firstMoves n w) ∂μ := by
    rw [← integral_add i3 i2]
    refine integral_mono (i3.add i2) i4 fun w => ?_
    change lowFun det z k (downFraction n w) * rejectProb (comboP det d Q) (a n) (firstMoves n w) +
      highFun z k (downFraction n w) ≤ rejectProb (comboP det d Q) (a n) (firstMoves n w)
    have r0 := rejectProb_nonneg (comboP det d Q) (a n) (firstMoves n w)
    have r1 := rejectProb_le_one (comboP det d Q) (a n) (firstMoves n w)
    have l := lowFun_mem det z k (downFraction n w)
    have m := highFun_mem z k (downFraction n w)
    by_cases hw : z + 1 / k ≤ downFraction n w
    · rw [rejectProb_eq_one (hn2 Q (firstMoves n w) hw)]; linarith
    · have : highFun z k (downFraction n w) = 0 := by
        unfold highFun
        rw [max_eq_left, min_eq_right zero_le_one]
        push Not at hw
        have : downFraction n w - z < 1 / k := by linarith
        rw [lt_div_iff₀ hk'] at this; linarith
      rw [this]; nlinarith
  rw [e1]; linarith

/-- **The liminf bound.** If the laws of `U_{k j}` under stationary laws `A j` converge weakly to a
probability measure `ν` on `[0,1]` and `k j` is strictly increasing, then the combined p-value rejects
at horizon `k j` with probability at least `∫ f_s dν - ε` for all large `j`. -/
theorem eventually_power_ge_of_tendsto (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {α : ℝ}
    {c : ℝ≥0∞} (ha : Levels a α c) (Q : ∀ n, (Fin n → Bool) → ℝ) {A : ℕ → Measure (ℕ → Bool)}
    {k : ℕ → ℕ} (hk : StrictMono k) (hA : ∀ j, IsProbabilityMeasure (A j))
    (hs : ∀ j, MeasurePreserving shift (A j) (A j)) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ν (Set.Icc 0 1)ᶜ = 0)
    (hlim : ∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
      (𝓝 (∫ u, f u ∂ν))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∫ u, cost det α (cutoff d c) u ∂ν - ε ≤
      ∫ w, rejectProb (comboP det d (Q (k j))) (a (k j)) (firstMoves (k j) w) ∂(A j) := by
  set z := cutoff d c with hz
  have hz1 : z ≤ 1 := cutoff_le_one h0 h1
  have hzα : z = 1 → α = 0 := fun h => level_eq_zero_of_lt_cutoff h0 h1 ha (h1.trans_eq h.symm)
  have hg : ∀ i, Continuous fun u => α * lowFun det z i u + highFun z i u := fun i =>
    (continuous_const.mul (continuous_lowFun det z i)).add (continuous_highFun z i)
  have hb : ∀ i u, ‖α * lowFun det z i u + highFun z i u‖ ≤ 1 := by
    intro i u
    have l := lowFun_mem det z i u
    have m := highFun_mem z i u
    have hα0 := ha.2.1
    have hα1 := ha.2.2.1
    rw [Real.norm_of_nonneg (by nlinarith)]
    nlinarith
  have hdom : Tendsto (fun i => ∫ u, (α * lowFun det z i u + highFun z i u) ∂ν) atTop
      (𝓝 (∫ u, cost det α z u ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun i => (hg i).aestronglyMeasurable) (integrable_const _)
      (fun i => ae_of_all _ (hb i)) ?_
    have : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hν
    filter_upwards [this] with u hu
    exact tendsto_lowFun det hzα hz1 hu.1 hu.2
  obtain ⟨i, hi, hi1⟩ := ((hdom.eventually_const_lt
    (show ∫ u, cost det α z u ∂ν - ε / 3 < _ by linarith)).and (eventually_ge_atTop 1)).exists
  let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ (hg i) 1 (hb i)
  have hf := (hlim f).eventually_const_lt
    (show ∫ u, f u ∂ν - ε / 3 < _ by linarith)
  filter_upwards [hf, hk.tendsto_atTop.eventually
    (eventually_power_ge h0 h1 det ha hi1 (show 0 < ε / 3 by linarith))] with j hj1 hj2
  have h3 := hj2 (Q (k j)) (A j) (hA j) (hs j)
  have e1 : ∀ u, f u = α * lowFun det z i u + highFun z i u := fun u => rfl
  simp only [e1] at hj1
  linarith

/-- The observed down fraction as a point of the unit interval. -/
def unitFraction (n : ℕ) (w : ℕ → Bool) : unitInterval :=
  ⟨downFraction n w, downFraction_nonneg n w, downFraction_le_one n w⟩

/-- Every sequence of laws of down fractions has a weakly convergent subsequence, and the limit is a
probability measure on `[0,1]`. -/
theorem exists_subseq_tendsto (A : ℕ → Measure (ℕ → Bool)) (hA : ∀ j, IsProbabilityMeasure (A j))
    (k : ℕ → ℕ) : ∃ (φ : ℕ → ℕ) (ν : Measure ℝ), StrictMono φ ∧ IsProbabilityMeasure ν ∧
      ν (Set.Icc 0 1)ᶜ = 0 ∧ ∀ f : ℝ →ᵇ ℝ,
        Tendsto (fun j => ∫ w, f (downFraction (k (φ j)) w) ∂(A (φ j))) atTop (𝓝 (∫ u, f u ∂ν)) := by
  have hm : ∀ n, Measurable (unitFraction n) := fun n => (measurable_downFraction n).subtype_mk
  let P : ℕ → ProbabilityMeasure unitInterval := fun j =>
    ⟨(A j).map (unitFraction (k j)), by
      have := hA j; exact (Measure.isProbabilityMeasure_map_iff (hm _).aemeasurable).2 inferInstance⟩
  obtain ⟨L, φ, hφ, hL⟩ := CompactSpace.tendsto_subseq P
  refine ⟨φ, (L : Measure unitInterval).map Subtype.val, hφ,
    (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).2 inferInstance, ?_, fun f => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc.compl]
    have : (Subtype.val : unitInterval → ℝ) ⁻¹' (Set.Icc 0 1)ᶜ = ∅ := by
      ext u; simpa using fun _ => u.2.2
    rw [this, measure_empty]
  · have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hL)
      (f.compContinuous ⟨Subtype.val, continuous_subtype_val⟩)
    rw [integral_map measurable_subtype_coe.aemeasurable f.continuous.aestronglyMeasurable]
    refine h.congr fun j => ?_
    change ∫ u, f u.1 ∂((A (φ j)).map (unitFraction (k (φ j)))) = _
    exact integral_map (f := fun u : unitInterval => f u.1) (hm _).aemeasurable
      (f.continuous.comp continuous_subtype_val).aestronglyMeasurable

/-- **The uniform lower bound.** Let `𝓑 n` be classes of stationary probability laws and let `V` be at
most `∫ f_s dν` for every weak limit `ν` of the laws of `U_{k j}` under some `A j ∈ 𝓑 (k j)` with
`k` strictly increasing. Then for every `ε > 0`, for all large `n`, the combined p-value rejects at
level `α_n` with probability at least `V - ε` under every law in `𝓑 n`. -/
theorem eventually_forall_power_ge (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {α : ℝ}
    {c : ℝ≥0∞} (ha : Levels a α c) (Q : ∀ n, (Fin n → Bool) → ℝ)
    (𝓑 : ℕ → Set (Measure (ℕ → Bool)))
    (hB : ∀ n, ∀ μ ∈ 𝓑 n, IsProbabilityMeasure μ ∧ MeasurePreserving shift μ μ) {V : ℝ}
    (hV : ∀ (A : ℕ → Measure (ℕ → Bool)) (k : ℕ → ℕ) (ν : Measure ℝ), StrictMono k →
      (∀ j, A j ∈ 𝓑 (k j)) → IsProbabilityMeasure ν → ν (Set.Icc 0 1)ᶜ = 0 →
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
        (𝓝 (∫ u, f u ∂ν))) → V ≤ ∫ u, cost det α (cutoff d c) u ∂ν) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ μ ∈ 𝓑 n,
      V - ε ≤ ∑ x, prefixLaw μ n x * rejectProb (comboP det d (Q n)) (a n) x := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨k, hk, hbad⟩ := extraction_of_frequently_atTop hcon
  push Not at hbad
  choose A hA hlt using hbad
  obtain ⟨φ, ν, hφ, hν, hν0, hlim⟩ := exists_subseq_tendsto A (fun j => (hB _ _ (hA j)).1) k
  have hVν := hV (fun j => A (φ j)) (fun j => k (φ j)) ν (hk.comp hφ) (fun j => hA _) hν hν0 hlim
  obtain ⟨j, hj⟩ := (eventually_power_ge_of_tendsto h0 h1 det ha Q (A := fun j => A (φ j))
    (k := fun j => k (φ j)) (hk.comp hφ) (fun j => (hB _ _ (hA _)).1) (fun j => (hB _ _ (hA _)).2)
    hν0 hlim hε).exists
  have := (hB _ _ (hA (φ j))).1
  rw [integral_firstMoves (n := k (φ j))
    (rejectProb (comboP det d (Q (k (φ j)))) (a (k (φ j))))] at hj
  exact absurd (hlt (φ j)) (not_lt.2 (by linarith))

end

end OnePriceHistoryVersusEveryRisk
