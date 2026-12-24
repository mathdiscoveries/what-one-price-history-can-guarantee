/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Truncation
public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The central limit theorem for the down count

For independent moves with common down probability `0 < d < 1`, the centred down count divided by `√n`
converges in distribution to a normal law. So the binomial probability of at most `n d` down moves tends
to one half.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

open ProbabilityTheory

variable {d : ℝ}

/-- The indicator of a down move at time `i`. -/
def downInd (i : ℕ) (w : ℕ → Bool) : ℝ := if w i = true then 1 else 0

lemma measurable_downInd (i : ℕ) : Measurable (downInd i) :=
  Measurable.ite (measurableSet_down i) measurable_const measurable_const

lemma identDistrib_downInd (h0 : 0 ≤ d) (h1 : d ≤ 1) (i : ℕ) :
    IdentDistrib (downInd i) (downInd 0) (iidSource d) (iidSource d) := by
  have := isProbabilityMeasure_coin h0 h1
  let f : Bool → ℝ := fun b => if b = true then 1 else 0
  have hf : Measurable f := measurable_of_finite f
  have h : ∀ j, (iidSource d).map (downInd j) = (coin d).map f := by
    intro j
    have h2 := (measurePreserving_eval_infinitePi (fun _ : ℕ => coin d) j).map_eq
    rw [← h2, Measure.map_map hf (measurable_pi_apply j)]
    rfl
  exact ⟨(measurable_downInd i).aemeasurable, (measurable_downInd 0).aemeasurable, by rw [h, h]⟩

lemma iIndepFun_downInd (h0 : 0 ≤ d) (h1 : d ≤ 1) : iIndepFun downInd (iidSource d) := by
  have := isProbabilityMeasure_coin h0 h1
  exact iIndepFun_infinitePi (P := fun _ : ℕ => coin d)
    (X := fun _ (b : Bool) => if b = true then (1 : ℝ) else 0) fun _ => measurable_of_finite _

lemma integral_downInd (h0 : 0 ≤ d) (h1 : d ≤ 1) : ∫ w, downInd 0 w ∂(iidSource d) = d := by
  have := isProbabilityMeasure_iidSource h0 h1
  have h : downInd 0 = ({w | w 0 = true} : Set (ℕ → Bool)).indicator fun _ => 1 := by
    funext w; simp [downInd, Set.indicator]
  rw [h, integral_indicator_const _ (measurableSet_down 0), smul_eq_mul, mul_one]
  exact (iidSource_mem_sources h0 h1).2.2.1

lemma memLp_downInd (h0 : 0 ≤ d) (h1 : d ≤ 1) : MemLp (downInd 0) 2 (iidSource d) := by
  have := isProbabilityMeasure_iidSource h0 h1
  refine MemLp.of_bound (measurable_downInd 0).aestronglyMeasurable 1 (ae_of_all _ fun w => ?_)
  unfold downInd; split_ifs <;> simp

lemma variance_downInd (h0 : 0 ≤ d) (h1 : d ≤ 1) :
    Var[downInd 0; iidSource d] = d * (1 - d) := by
  have := isProbabilityMeasure_iidSource h0 h1
  have h : downInd 0 ^ 2 = downInd 0 := by
    funext w; simp only [Pi.pow_apply, downInd]; split_ifs <;> simp
  rw [variance_eq_sub (memLp_downInd h0 h1), h, integral_downInd h0 h1]
  ring

/-- The central limit theorem for the down count of independent moves. -/
theorem tendstoInDistribution_downCount (h0 : 0 ≤ d) (h1 : d ≤ 1)
    [IsProbabilityMeasure (iidSource d)] :
    TendstoInDistribution
      (fun (n : ℕ) (w : ℕ → Bool) => (√n)⁻¹ * ((downCount (firstMoves n w) : ℝ) - n * d))
      atTop id (fun _ => iidSource d) (gaussianReal 0 (d * (1 - d)).toNNReal) := by
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := iidSource d) (X := downInd)
    (Y := (id : ℝ → ℝ)) (P' := gaussianReal 0 (Var[downInd 0; iidSource d]).toNNReal)
    ⟨aemeasurable_id, Measure.map_id⟩ (memLp_downInd h0 h1) (iIndepFun_downInd h0 h1)
    (identDistrib_downInd h0 h1)
  rw [integral_downInd h0 h1] at h
  simp only [variance_downInd h0 h1] at h
  simp_rw [downCount_firstMoves]
  exact h

/-- A centred nondegenerate normal law gives mass one half to the nonpositive numbers. -/
lemma gaussianReal_Iic_zero {v : NNReal} (hv : v ≠ 0) : (gaussianReal 0 v).real (Set.Iic 0) = 1 / 2 := by
  have hna := nullSingletonClass_gaussianReal (μ := 0) hv
  have hm : (gaussianReal 0 v).real (Set.Ici 0) = (gaussianReal 0 v).real (Set.Iic 0) := by
    have h := gaussianReal_map_neg (μ := 0) (v := v)
    rw [neg_zero] at h
    conv_rhs => rw [← h]
    rw [map_measureReal_apply measurable_neg measurableSet_Iic]
    congr 1; ext x; simp
  have h2 := measureReal_union_add_inter (μ := gaussianReal 0 v) (s := Set.Iic (0 : ℝ))
    (t := Set.Ici 0) measurableSet_Ici
  rw [Set.Iic_union_Ici, Set.Iic_inter_Ici, Set.Icc_self, hm, probReal_univ] at h2
  have h3 : (gaussianReal 0 v).real {(0 : ℝ)} = 0 := by simp [measureReal_def]
  linarith

/-- **The lower bound tends to one half.** The binomial probability of at most `n d` down moves tends
to `1/2`. -/
theorem tendsto_lowerTail_floor (h0 : 0 < d) (h1 : d < 1) :
    Tendsto (fun n : ℕ => lowerTail d n ⌊(n : ℝ) * d⌋₊) atTop (𝓝 (1 / 2)) := by
  have := isProbabilityMeasure_iidSource h0.le h1.le
  have hv : (d * (1 - d)).toNNReal ≠ 0 := by
    simpa using mul_pos h0 (sub_pos.2 h1)
  have hna := nullSingletonClass_gaussianReal (μ := 0) hv
  have h := (tendstoInDistribution_downCount h0.le h1.le).tendsto
  have h2 := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h
    (E := Set.Iic (0 : ℝ)) (by simp [Measure.map_id])
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at h2
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h2
  change Tendsto _ _ (𝓝 ((gaussianReal 0 (d * (1 - d)).toNNReal).real (Set.Iic 0))) at h3
  rw [gaussianReal_Iic_zero hv] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hms : Measurable fun w : ℕ → Bool =>
      (√(n : ℝ))⁻¹ * ((downCount (firstMoves n w) : ℝ) - n * d) :=
    (measurable_of_finite fun x : Fin n → Bool =>
      (√(n : ℝ))⁻¹ * ((downCount x : ℝ) - n * d)).comp (measurable_firstMoves n)
  simp only [Function.comp_apply]
  rw [Measure.map_apply hms measurableSet_Iic]
  change (iidSource d).real _ = _
  have hset : (fun w : ℕ → Bool => (√(n : ℝ))⁻¹ * ((downCount (firstMoves n w) : ℝ) - n * d)) ⁻¹'
      Set.Iic 0 = {w | downCount (firstMoves n w) ≤ ⌊(n : ℝ) * d⌋₊} := by
    ext w
    rw [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
    rw [Nat.le_floor_iff (by positivity), mul_nonpos_iff_pos_imp_nonpos]
    have : 0 < (√(n : ℝ))⁻¹ := by positivity
    constructor
    · intro h; linarith [h.1 this]
    · intro h; exact ⟨fun _ => by linarith, fun _ => this.le⟩
  have hms2 : MeasurableSet {w : ℕ → Bool | downCount (firstMoves n w) ≤ ⌊(n : ℝ) * d⌋₊} := by
    rw [← hset]; exact hms measurableSet_Iic
  rw [hset, lowerTail_eq_sum_words]
  have h4 := integral_firstMoves (μ := iidSource d) (n := n)
    fun x => if downCount x ≤ ⌊(n : ℝ) * d⌋₊ then 1 else 0
  simp only [prefixLaw_iidSource h0.le h1.le, mul_ite, mul_one, mul_zero] at h4
  rw [← h4, ← integral_indicator_one hms2]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp [Set.indicator]

/-- The probability of at most `k` down moves is bounded below by one constant for all `n` and all
`k ≥ n d`. -/
theorem exists_le_lowerTail (h0 : 0 < d) (h1 : d < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n k : ℕ, (n : ℝ) * d ≤ k → c ≤ lowerTail d n k := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((tendsto_lowerTail_floor h0 h1).eventually (lt_mem_nhds (show (1 / 4 : ℝ) < 1 / 2 by norm_num)))
  have h : ∃ c : ℝ, 0 < c ∧ ∀ n ∈ Finset.range N, c ≤ lowerTail d n ⌊(n : ℝ) * d⌋₊ := by
    generalize Finset.range N = s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | insert a s ha ih =>
      obtain ⟨c, hc, h⟩ := ih
      refine ⟨min c (lowerTail d a ⌊(a : ℝ) * d⌋₊), lt_min hc (lowerTail_pos h0 h1 _ _), ?_⟩
      intro n hn
      rcases Finset.mem_insert.1 hn with rfl | hn
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h n hn)
  obtain ⟨c, hc, h⟩ := h
  refine ⟨min c (1 / 4), lt_min hc (by norm_num), fun n k hk => ?_⟩
  refine le_trans ?_ (lowerTail_mono h0 h1 n (Nat.floor_le_of_le hk))
  rcases lt_or_ge n N with hn | hn
  · exact (min_le_left _ _).trans (h n (Finset.mem_range.2 hn))
  · exact (min_le_right _ _).trans (hN n hn).le

end

end OnePriceHistoryVersusEveryRisk
