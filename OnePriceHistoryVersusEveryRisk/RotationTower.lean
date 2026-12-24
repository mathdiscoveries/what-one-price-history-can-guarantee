/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic
public import Mathlib.Dynamics.Ergodic.AddCircleAdd
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# A tower over an irrational rotation

The unit circle is cut into arcs of prescribed lengths. A point of the tower is a level in
`{0, …, ℓ}` and a point of the circle. One step moves up one level, and from the top level it returns
to level `0` and rotates the circle by `√2`. This map preserves the product of the uniform laws and
is ergodic.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The representative in `(0,1]` of a point of the unit circle. -/
def circleRep (y : UnitAddCircle) : ℝ := (AddCircle.equivIoc (1 : ℝ) 0 y : ℝ)

lemma measurable_circleRep : Measurable circleRep :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (1 : ℝ) 0).measurable

lemma circleRep_pos (y : UnitAddCircle) : 0 < circleRep y := (AddCircle.equivIoc (1 : ℝ) 0 y).2.1

lemma circleRep_le_one (y : UnitAddCircle) : circleRep y ≤ 1 :=
  (AddCircle.equivIoc (1 : ℝ) 0 y).2.2.trans_eq (zero_add 1)

lemma circleRep_coe {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) : circleRep (x : UnitAddCircle) = x := by
  have hx : x ∈ Set.Ioc (0 : ℝ) (0 + 1) := ⟨h0, by simpa using h1⟩
  have := AddCircle.equivIoc_coe_eq (p := (1 : ℝ)) (a := 0) hx
  unfold circleRep
  rw [this]

lemma coe_circleRep (y : UnitAddCircle) : ((circleRep y : ℝ) : UnitAddCircle) = y :=
  (AddCircle.equivIoc (1 : ℝ) 0).left_inv y

/-- The representative after a rotation by `θ ∈ [0,1)`. -/
lemma circleRep_add (y : UnitAddCircle) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    circleRep (y + (θ : UnitAddCircle)) =
      if circleRep y ≤ 1 - θ then circleRep y + θ else circleRep y + θ - 1 := by
  have hp := circleRep_pos y
  have hl := circleRep_le_one y
  have e : y + (θ : UnitAddCircle) = ((circleRep y + θ : ℝ) : UnitAddCircle) := by
    rw [AddCircle.coe_add, coe_circleRep]
  split_ifs with h
  · rw [e, circleRep_coe (by linarith) (by linarith)]
  · have e2 : ((circleRep y + θ : ℝ) : UnitAddCircle) = ((circleRep y + θ - 1 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [e, e2, circleRep_coe (by linarith) (by linarith)]

/-! ## Arcs -/

/-- The left end of the arc with index `j`. -/
def arcStart (a : ℕ → ℝ) (j : ℕ) : ℝ := ∑ i ∈ Finset.range j, a i

/-- The number of `j < k` with `arcStart a (j + 1) < x`. For nonnegative `a` and `i < k`, it equals `i`
when `x` lies in the arc `(arcStart a i, arcStart a (i + 1)]`. -/
def arcIndex (a : ℕ → ℝ) (k : ℕ) (x : ℝ) : ℕ :=
  ((Finset.range k).filter fun j => arcStart a (j + 1) < x).card

lemma monotone_arcStart {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) : Monotone (arcStart a) :=
  monotone_nat_of_le_succ fun n => by simp [arcStart, Finset.sum_range_succ, ha n]

lemma arcIndex_eq {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {k i : ℕ} (hi : i < k) {x : ℝ}
    (h1 : arcStart a i < x) (h2 : x ≤ arcStart a (i + 1)) : arcIndex a k x = i := by
  have : ((Finset.range k).filter fun j => arcStart a (j + 1) < x) = Finset.range i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨-, h⟩
      by_contra hij
      exact absurd (h.trans_le h2) (not_lt.2 (monotone_arcStart ha (by omega)))
    · intro h
      exact ⟨h.trans hi, (monotone_arcStart ha (by omega : j + 1 ≤ i)).trans_lt h1⟩
  rw [arcIndex, this, Finset.card_range]

lemma measurable_arcIndex (a : ℕ → ℝ) (k : ℕ) : Measurable (arcIndex a k) := by
  have : arcIndex a k = fun x =>
      ∑ j ∈ Finset.range k, (Set.Ioi (arcStart a (j + 1))).indicator (fun _ => 1) x := by
    funext x
    rw [arcIndex, Finset.card_filter]
    rfl
  rw [this]
  exact Finset.measurable_sum _ fun j _ => measurable_const.indicator measurableSet_Ioi

/-- If the nonnegative lengths `a 0, …, a (k - 1)` have sum `1`, the arc with index `i` has length
`a i`. -/
lemma integral_arcIndex {a : ℕ → ℝ} (ha : ∀ i, 0 ≤ a i) {k : ℕ}
    (h1 : ∑ i ∈ Finset.range k, a i = 1) (F : ℕ → ℝ) :
    ∫ y : UnitAddCircle, F (arcIndex a k (circleRep y)) = ∑ i ∈ Finset.range k, a i * F i := by
  rw [← UnitAddCircle.integral_preimage 0, zero_add]
  have e1 : ∫ x in Set.Ioc (0 : ℝ) 1, F (arcIndex a k (circleRep (x : UnitAddCircle))) =
      ∫ x in Set.Ioc (0 : ℝ) 1, F (arcIndex a k x) :=
    setIntegral_congr_fun measurableSet_Ioc fun x hx => by
      simp only [circleRep_coe hx.1 hx.2]
  rw [e1, ← intervalIntegral.integral_of_le zero_le_one]
  have h0 : arcStart a 0 = 0 := by simp [arcStart]
  have hk : arcStart a k = 1 := h1
  have hmono := monotone_arcStart ha
  have hcongr : ∀ i < k, Set.EqOn (fun _ => F i) (fun x => F (arcIndex a k x))
      (Set.uIoc (arcStart a i) (arcStart a (i + 1))) := by
    intro i hi x hx
    rw [Set.uIoc_of_le (hmono i.le_succ)] at hx
    simp only [arcIndex_eq ha hi hx.1 hx.2]
  have hint : ∀ i < k, IntervalIntegrable (fun x => F (arcIndex a k x)) volume (arcStart a i)
      (arcStart a (i + 1)) := fun i hi =>
    (intervalIntegrable_const (c := F i)).congr (hcongr i hi)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [h0, hk] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← intervalIntegral.integral_congr_ae
    (ae_of_all _ fun x hx => hcongr i (Finset.mem_range.1 hi) hx)]
  simp [arcStart, Finset.sum_range_succ]

/-! ## The tower -/

variable {ℓ : ℕ}

/-- The rotation angle `√2` on the unit circle. -/
def angle : UnitAddCircle := ((√2 : ℝ) : UnitAddCircle)

lemma ergodic_rotation : Ergodic (fun y : UnitAddCircle => y + angle) := by
  refine AddCircle.ergodic_add_right.2 (AddCircle.denseRange_zsmul_iff.1 ?_)
  exact AddCircle.denseRange_zsmul_coe_iff.2 (by simpa using irrational_sqrt_two)

/-- One step of the tower map. -/
def towerStep (p : Fin (ℓ + 1) × UnitAddCircle) : Fin (ℓ + 1) × UnitAddCircle :=
  (p.1 + 1, if p.1 = Fin.last ℓ then p.2 + angle else p.2)

/-- The uniform law on the levels. -/
def levelLaw (ℓ : ℕ) : Measure (Fin (ℓ + 1)) := ((ℓ + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.count

instance : IsProbabilityMeasure (levelLaw ℓ) := ⟨by
  simp only [levelLaw, Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- The uniform law on the tower. -/
def towerLaw (ℓ : ℕ) : Measure (Fin (ℓ + 1) × UnitAddCircle) := (levelLaw ℓ).prod volume

instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩

instance : IsProbabilityMeasure (towerLaw ℓ) := by unfold towerLaw; infer_instance

lemma measurePreserving_level : MeasurePreserving (fun r : Fin (ℓ + 1) => r + 1) (levelLaw ℓ)
    (levelLaw ℓ) := by
  refine ⟨measurable_of_finite _, ?_⟩
  have h : Measure.map (fun r : Fin (ℓ + 1) => r + 1) Measure.count = Measure.count := by
    refine Measure.ext_of_singleton fun r => ?_
    rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton r)]
    have : (fun r : Fin (ℓ + 1) => r + 1) ⁻¹' {r} = {r - 1} := by
      ext s
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      exact eq_sub_iff_add_eq.symm
    rw [this, Measure.count_singleton, Measure.count_singleton]
  rw [levelLaw, Measure.map_smul, h]
  exact (measurable_of_finite _).aemeasurable

lemma measurePreserving_towerStep : MeasurePreserving (towerStep (ℓ := ℓ)) (towerLaw ℓ)
    (towerLaw ℓ) := by
  refine measurePreserving_level.skew_product
    (g := fun r y => if r = Fin.last ℓ then y + angle else y) ?_ (ae_of_all _ fun r => ?_)
  · refine measurable_from_prod_countable_right fun r => ?_
    by_cases h : r = Fin.last ℓ
    · simpa [h] using measurable_id.add_const angle
    · simpa [h] using (measurable_id' : Measurable fun y : UnitAddCircle => y)
  · by_cases h : r = Fin.last ℓ
    · simpa [h] using ergodic_rotation.map_eq
    · simp [h]

/-- The tower map is ergodic. -/
lemma ergodic_towerStep : Ergodic (towerStep (ℓ := ℓ)) (towerLaw ℓ) := by
  refine Ergodic.of_preimage_eq measurePreserving_towerStep fun A hA hinv => ?_
  have hmem : ∀ p, towerStep p ∈ A ↔ p ∈ A := fun p => by
    conv_rhs => rw [← hinv]
    rfl
  let B : Set UnitAddCircle := {y | ((0 : Fin (ℓ + 1)), y) ∈ A}
  have hBm : MeasurableSet B := measurable_prodMk_left hA
  have hlev : ∀ (r : Fin (ℓ + 1)) (y : UnitAddCircle), (r, y) ∈ A ↔ y ∈ B := by
    intro r y
    induction r using Fin.induction with
    | zero => rfl
    | succ i ih =>
      rw [← ih, ← hmem (i.castSucc, y)]
      simp [towerStep, Fin.castSucc_ne_last, Fin.coeSucc_eq_succ]
  have hB : (fun y : UnitAddCircle => y + angle) ⁻¹' B = B := by
    ext y
    have h1 := hmem (Fin.last ℓ, y)
    rw [hlev (Fin.last ℓ) y] at h1
    have h2 : towerStep (Fin.last ℓ, y) = (0, y + angle) := by simp [towerStep]
    rw [h2] at h1
    exact h1
  have hset : A = Prod.snd ⁻¹' B := by
    ext ⟨r, y⟩; exact hlev r y
  rw [hset]
  have h2 := ergodic_rotation.aeconst_set hBm.nullMeasurableSet (by rw [hB])
  have h3 : MeasurePreserving Prod.snd (towerLaw ℓ) (volume : Measure UnitAddCircle) :=
    measurePreserving_snd
  exact (h3.aeconst_preimage hBm.nullMeasurableSet).2 h2

lemma integral_towerLaw (f : Fin (ℓ + 1) × UnitAddCircle → ℝ) (hf : Integrable f (towerLaw ℓ)) :
    ∫ p, f p ∂(towerLaw ℓ) = (∑ r, ∫ y, f (r, y)) / (ℓ + 1) := by
  rw [towerLaw, integral_prod _ hf, levelLaw, integral_smul_measure, integral_count]
  have : ((ℓ : ℝ≥0∞) + 1).toReal = ℓ + 1 := by
    rw [ENNReal.toReal_add (by simp) (by simp)]; simp
  simp [div_eq_inv_mul, this]

end

end OnePriceHistoryVersusEveryRisk
