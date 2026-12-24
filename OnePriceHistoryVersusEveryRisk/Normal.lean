/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Uniform normal approximation for the down count of independent moves

The central limit theorem gives pointwise convergence of the distribution functions. Monotonicity and
the Lipschitz bound for the normal distribution function make it uniform.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The standard normal distribution function. -/
abbrev normalCdf (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

lemma normalCdf_sub_le {x y : ℝ} (h : x ≤ y) : normalCdf y - normalCdf x ≤ y - x := by
  have e : normalCdf y - normalCdf x = (gaussianReal 0 1).real (Set.Ioc x y) := by
    rw [normalCdf, normalCdf, cdf_eq_real, cdf_eq_real, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 h) measurableSet_Iic]
  rw [e, measureReal_def, gaussianReal_apply _ one_ne_zero]
  refine ENNReal.toReal_le_of_le_ofReal (by linarith) ?_
  calc ∫⁻ u in Set.Ioc x y, gaussianPDF 0 1 u ≤ ∫⁻ _ in Set.Ioc x y, 1 := by
        refine lintegral_mono fun u => ?_
        rw [gaussianPDF, ← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [gaussianPDFReal]
        have h1 : (√(2 * Real.pi * ((1 : NNReal) : ℝ)))⁻¹ ≤ 1 := by
          refine inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 ?_)
          have := Real.two_le_pi
          simp only [NNReal.coe_one]; linarith
        have h2 : Real.exp (-(u - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ))) ≤ 1 := by
          refine Real.exp_le_one_iff.2 ?_
          simp only [NNReal.coe_one]
          have := sq_nonneg (u - 0)
          linarith
        exact mul_le_one₀ h1 (Real.exp_pos _).le h2
    _ = ENNReal.ofReal (y - x) := by simp

lemma normalCdf_abs_sub_le (x y : ℝ) : |normalCdf y - normalCdf x| ≤ |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 (monotone_cdf _ h)), abs_of_nonneg (sub_nonneg.2 h)]
    exact normalCdf_sub_le h
  · rw [abs_sub_comm, abs_sub_comm y, abs_of_nonneg (sub_nonneg.2 (monotone_cdf _ h)),
      abs_of_nonneg (sub_nonneg.2 h)]
    exact normalCdf_sub_le h

lemma normalCdf_neg (x : ℝ) : normalCdf (-x) = 1 - normalCdf x := by
  have h : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hn := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [normalCdf, normalCdf, cdf_eq_real, cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic]
  conv_lhs => rw [← h]
  rw [map_measureReal_apply measurable_neg measurableSet_Iic]
  have e1 : (fun x : ℝ => -x) ⁻¹' Set.Iic (-x) = Set.Ici x := by ext; simp
  rw [e1, Set.compl_Iic]
  exact measureReal_congr Ioi_ae_eq_Ici.symm

/-- Pointwise convergence of nondecreasing functions with values in `[0,1]` to the normal
distribution function is uniform. -/
lemma eventually_uniform_of_monotone {G : ℕ → ℝ → ℝ} (hm : ∀ n, Monotone (G n))
    (h0 : ∀ n t, 0 ≤ G n t) (h1 : ∀ n t, G n t ≤ 1)
    (hG : ∀ t, Tendsto (fun n => G n t) atTop (𝓝 (normalCdf t))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |G n t - normalCdf t| ≤ ε := by
  set η := ε / 3 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  obtain ⟨A, hA⟩ := ((tendsto_cdf_atBot (gaussianReal 0 1)).eventually_le_const hη0).exists
  obtain ⟨B, hB⟩ := ((tendsto_cdf_atTop (gaussianReal 0 1)).eventually_const_le
    (show 1 - η < 1 by linarith)).exists
  set N := ⌈(B - A) / η⌉₊ + 1 with hN
  have hgrid : ∀ᶠ n in atTop, ∀ i ∈ Finset.range (N + 1),
      |G n (A + i * η) - normalCdf (A + i * η)| ≤ η := by
    rw [Filter.eventually_all_finset]
    intro i _
    have := (hG (A + i * η)).sub_const (normalCdf (A + i * η))
    rw [sub_self] at this
    simpa using this.abs.eventually_le_const (by simpa using hη0)
  filter_upwards [hgrid] with n hn t
  have hΦm := monotone_cdf (gaussianReal 0 1)
  have g0 := hn 0 (by simp)
  simp only [Nat.cast_zero, zero_mul, add_zero] at g0
  have gN := hn N (by simp)
  have hBN : B ≤ A + N * η := by
    have : (B - A) / η ≤ N := (Nat.le_ceil _).trans (by rw [hN]; push_cast; linarith)
    rw [div_le_iff₀ hη0] at this; linarith
  have hΦ0 := cdf_nonneg (gaussianReal 0 1) t
  have hΦ1 := cdf_le_one (gaussianReal 0 1) t
  have e3 : ε = 3 * η := by rw [hη]; ring
  rw [abs_le] at g0 gN ⊢
  change normalCdf A ≤ η at hA
  change 1 - η ≤ normalCdf B at hB
  change 0 ≤ normalCdf t at hΦ0
  change normalCdf t ≤ 1 at hΦ1
  rcases lt_or_ge t A with h | h
  · have a1 := hm n h.le
    have a2 : normalCdf t ≤ normalCdf A := hΦm h.le
    have a3 := h0 n t
    constructor <;> linarith
  rcases le_or_gt (A + N * η) t with h' | h'
  · have a1 := hm n h'
    have a2 : normalCdf B ≤ normalCdf (A + N * η) := hΦm hBN
    have a3 := h1 n t
    have a4 : normalCdf (A + N * η) ≤ normalCdf t := hΦm h'
    constructor <;> linarith
  · set i := ⌊(t - A) / η⌋₊ with hi
    have hnn : 0 ≤ (t - A) / η := div_nonneg (by linarith) hη0.le
    have i1 : A + i * η ≤ t := by
      have := Nat.floor_le hnn
      rw [le_div_iff₀ hη0] at this; linarith
    have i2 : t ≤ A + ((i + 1 : ℕ) : ℝ) * η := by
      have := (Nat.lt_floor_add_one ((t - A) / η)).le
      rw [div_le_iff₀ hη0] at this; push_cast; linarith
    have i3 : i < N := by
      rw [hi, Nat.floor_lt hnn, div_lt_iff₀ hη0]; linarith
    have b1 := hn i (Finset.mem_range.2 (by omega))
    have b2 := hn (i + 1) (Finset.mem_range.2 (by omega))
    rw [abs_le] at b1 b2
    have c1 := normalCdf_sub_le i1
    have c2 := normalCdf_sub_le i2
    have d1 := hm n i1
    have d2 := hm n i2
    push_cast at *
    constructor <;> linarith

/-- The standardized down count of the first `n` moves, for independent moves with down probability
`q`. -/
def stdCount (q : ℝ) (n : ℕ) (w : ℕ → Bool) : ℝ :=
  (√(n * (q * (1 - q))))⁻¹ * ((downCount (firstMoves n w) : ℝ) - n * q)

lemma measurable_stdCount (q : ℝ) (n : ℕ) : Measurable (stdCount q n) :=
  (measurable_of_finite fun x : Fin n → Bool =>
    (√(n * (q * (1 - q))))⁻¹ * ((downCount x : ℝ) - n * q)).comp (measurable_firstMoves n)

/-- Convergence in distribution to the standard normal law implies pointwise convergence of the
distribution functions. -/
lemma tendsto_cdf_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} (hZ : ∀ n, Measurable (Z n))
    (h : TendstoInDistribution Z atTop id (fun _ => P) (gaussianReal 0 1)) (t : ℝ) :
    Tendsto (fun n => P.real {w | Z n w ≤ t}) atTop (𝓝 (normalCdf t)) := by
  have hn := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  have h1 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Set.Iic t) (by
      change ((gaussianReal 0 1).map id) (frontier (Set.Iic t)) = 0
      rw [Measure.map_id, frontier_Iic]; exact measure_singleton t)
  have h2 : Tendsto (fun n => (P.map (Z n)) (Set.Iic t)) atTop
      (𝓝 (((gaussianReal 0 1).map id) (Set.Iic t))) := h1
  rw [Measure.map_id] at h2
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top (gaussianReal 0 1) (Set.Iic t))).comp h2
  rw [normalCdf, cdf_eq_real]
  refine h3.congr fun n => ?_
  rw [Function.comp, Measure.map_apply (hZ n) measurableSet_Iic]; rfl

/-- One standardized move: `(1 - q)/σ` for a down move and `-q/σ` for an up move, with
`σ = √(q (1 - q))`. -/
def stdStep (q : ℝ) (b : Bool) : ℝ := ((if b = true then 1 else 0) - q) / √(q * (1 - q))

lemma map_iidSource_eval {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (i : ℕ) :
    (iidSource q).map (fun w => w i) = coin q := by
  have hc := isProbabilityMeasure_coin h0 h1
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => coin q) i).map_eq

lemma integral_stdStep {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (f : ℝ → ℝ) :
    ∫ w, f (stdStep q (w 0)) ∂(iidSource q) = q * f (stdStep q true) + (1 - q) * f (stdStep q false) := by
  have hc := isProbabilityMeasure_coin h0 h1
  have m0 : Measurable fun w : ℕ → Bool => w 0 := measurable_pi_apply 0
  have e : ∫ w, f (stdStep q (w 0)) ∂(iidSource q) = ∫ b, f (stdStep q b) ∂(coin q) := by
    rw [← map_iidSource_eval h0 h1 0]
    exact (integral_map (f := fun b : Bool => f (stdStep q b)) m0.aemeasurable
      (measurable_of_finite _).aestronglyMeasurable).symm
  rw [e, integral_fintype (Integrable.of_finite)]
  simp [measureReal_def, coin_singleton, coinMass, h0, h1]

lemma tendstoInDistribution_stdCount {q : ℝ} (h0 : 0 < q) (h1 : q < 1)
    [IsProbabilityMeasure (iidSource q)] :
    TendstoInDistribution (fun n => stdCount q n) atTop id (fun _ => iidSource q)
      (gaussianReal 0 1) := by
  have hc := isProbabilityMeasure_coin h0.le h1.le
  have hv : 0 < q * (1 - q) := mul_pos h0 (by linarith)
  have hs0 : 0 < √(q * (1 - q)) := Real.sqrt_pos.2 hv
  have hss : √(q * (1 - q)) ^ 2 = q * (1 - q) := Real.sq_sqrt hv.le
  have hg : Measurable (stdStep q) := measurable_of_finite _
  have hind : iIndepFun (fun (i : ℕ) (w : ℕ → Bool) => stdStep q (w i)) (iidSource q) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin q) (X := fun _ => stdStep q) (fun _ => hg)
  have hXm : ∀ i : ℕ, Measurable fun w : ℕ → Bool => stdStep q (w i) :=
    fun i => hg.comp (measurable_pi_apply i)
  have hident : ∀ i : ℕ, IdentDistrib (fun w : ℕ → Bool => stdStep q (w i))
      (fun w => stdStep q (w 0)) (iidSource q) (iidSource q) := by
    intro i
    refine ⟨(hXm i).aemeasurable, (hXm 0).aemeasurable, ?_⟩
    have : ∀ i : ℕ, (iidSource q).map (fun w => stdStep q (w i)) = (coin q).map (stdStep q) :=
      fun i => by
        rw [← map_iidSource_eval h0.le h1.le i, Measure.map_map hg (measurable_pi_apply i)]; rfl
    rw [this, this]
  have hmean : ∫ w, stdStep q (w 0) ∂(iidSource q) = 0 := by
    rw [integral_stdStep h0.le h1.le fun x => x]
    simp only [stdStep, ite_true, Bool.false_eq_true, ite_false]
    ring
  have hsq : ∫ w, stdStep q (w 0) ^ 2 ∂(iidSource q) = 1 := by
    rw [integral_stdStep h0.le h1.le fun x => x ^ 2]
    simp only [stdStep, ite_true, Bool.false_eq_true, ite_false, div_pow, hss]
    have : (1 : ℝ) - q ≠ 0 := by linarith
    field_simp
    ring
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (P := iidSource q)
    (P' := gaussianReal 0 1) (Y := id) (X := fun (i : ℕ) (w : ℕ → Bool) => stdStep q (w i))
    HasLaw.id hmean hsq hind hident
  refine hclt.congr (fun n => ae_of_all _ fun w => ?_) (ae_of_all _ fun _ => rfl)
  have : ∑ k ∈ Finset.range n, stdStep q (w k) =
      ((downCount (firstMoves n w) : ℝ) - n * q) / √(q * (1 - q)) := by
    simp only [stdStep]
    rw [downCount_firstMoves, ← Finset.sum_div, Finset.sum_sub_distrib]; simp
  change (√(n : ℝ))⁻¹ * ∑ k ∈ Finset.range n, stdStep q (w k) = stdCount q n w
  rw [this, stdCount, Real.sqrt_mul (Nat.cast_nonneg n), mul_inv, div_eq_mul_inv]; ring

/-- The central limit theorem for the down count, uniformly in the threshold. -/
lemma eventually_stdCount_uniform {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t, |(iidSource q).real {w | stdCount q n w ≤ t} - normalCdf t| ≤ ε := by
  have hP := isProbabilityMeasure_iidSource h0.le h1.le
  refine eventually_uniform_of_monotone
    (G := fun n t => (iidSource q).real {w | stdCount q n w ≤ t}) (fun n s t hst => ?_)
    (fun _ _ => measureReal_nonneg) (fun _ _ => measureReal_le_one)
    (tendsto_cdf_of_tendstoInDistribution (Z := fun n => stdCount q n) (measurable_stdCount q)
      (tendstoInDistribution_stdCount h0 h1)) hε
  exact measureReal_mono (s₁ := {w | stdCount q n w ≤ s}) (s₂ := {w | stdCount q n w ≤ t})
    fun w (hw : stdCount q n w ≤ s) => le_trans hw hst

/-- The upper tail of the standardized down count, uniformly in the threshold. -/
lemma eventually_stdCount_tail {q : ℝ} (h0 : 0 < q) (h1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t,
      |(iidSource q).real {w | t ≤ stdCount q n w} - normalCdf (-t)| ≤ ε := by
  have hP := isProbabilityMeasure_iidSource h0.le h1.le
  filter_upwards [eventually_stdCount_uniform h0 h1 (half_pos hε)] with n hn t
  have hm := measurable_stdCount q n
  have a1 : 1 - (iidSource q).real {w | stdCount q n w ≤ t} ≤
      (iidSource q).real {w | t ≤ stdCount q n w} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)]
    refine measureReal_mono fun w hw => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw ⊢
    exact hw.le
  have a2 : (iidSource q).real {w | t ≤ stdCount q n w} ≤
      1 - (iidSource q).real {w | stdCount q n w ≤ t - ε / 2} := by
    rw [← probReal_compl_eq_one_sub (measurableSet_le hm measurable_const)]
    refine measureReal_mono fun w hw => ?_
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hw ⊢
    linarith
  have b1 := abs_le.1 (hn t)
  have b2 := abs_le.1 (hn (t - ε / 2))
  have b3 := normalCdf_sub_le (show t - ε / 2 ≤ t by linarith)
  rw [normalCdf_neg, abs_le]
  constructor <;> linarith

end

end OnePriceHistoryVersusEveryRisk
