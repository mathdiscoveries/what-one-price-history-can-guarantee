/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Defs

/-!
# The alternating source

The source that alternates between down and up moves, with a fair choice of the first move, is
stationary and ergodic with down frequency `1/2` and entropy rate `0`. It is not mixing.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The alternating history whose first move is `b`. -/
def alternating (b : Bool) : ℕ → Bool := fun i => if i % 2 = 0 then b else !b

/-- The alternating source: a fair choice between the two alternating histories. -/
def altSource : Measure (ℕ → Bool) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac (alternating true) +
    ENNReal.ofReal (1 / 2) • Measure.dirac (alternating false)

lemma shift_alternating (b : Bool) : shift (alternating b) = alternating (!b) := by
  funext i
  simp only [shift, alternating]
  rcases Nat.mod_two_eq_zero_or_one i with h | h
  · simp [h, Nat.add_mod]
  · simp [h, Nat.add_mod]

lemma altSource_real {s : Set (ℕ → Bool)} (hs : MeasurableSet s) :
    altSource.real s = (1 / 2) * s.indicator (fun _ => 1) (alternating true) +
      (1 / 2) * s.indicator (fun _ => 1) (alternating false) := by
  rw [measureReal_def]
  simp only [altSource, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ hs, smul_eq_mul]
  by_cases h1 : alternating true ∈ s <;> by_cases h2 : alternating false ∈ s <;>
    simp [h1, h2, ENNReal.toReal_add]

instance isProbabilityMeasure_altSource : IsProbabilityMeasure altSource := by
  constructor
  simp only [altSource, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

lemma ae_altSource_iff {p : (ℕ → Bool) → Prop} :
    (∀ᵐ w ∂altSource, p w) ↔ p (alternating true) ∧ p (alternating false) := by
  have h : ENNReal.ofReal (1 / 2) ≠ 0 := by simp
  rw [altSource, ae_add_measure_iff, Measure.ae_ennreal_smul_measure_iff h,
    Measure.ae_ennreal_smul_measure_iff h, ae_dirac_eq, ae_dirac_eq]
  simp

lemma ergodic_altSource : Ergodic shift altSource := by
  have hm : Measurable shift := by unfold shift; fun_prop
  refine ⟨⟨hm, ?_⟩, ⟨fun s _ hinv => ?_⟩⟩
  · rw [altSource, Measure.map_add _ _ hm, Measure.map_smul, Measure.map_smul,
      Measure.map_dirac' hm, Measure.map_dirac' hm, shift_alternating, shift_alternating]
    · exact add_comm _ _
    all_goals exact hm.aemeasurable
  · have h := (ae_altSource_iff.1 (Filter.eventuallyEqSet_iff.1 hinv)).1
    rw [Set.mem_preimage, shift_alternating] at h
    rw [eventuallyEmptyOrUniv_iff]
    by_cases ht : alternating true ∈ s
    · exact .inl (ae_altSource_iff.2 ⟨ht, h.2 ht⟩)
    · exact .inr (ae_altSource_iff.2 ⟨ht, fun h' => ht (h.1 h')⟩)

lemma measurableSet_first_down : MeasurableSet {w : ℕ → Bool | w 0 = true} := by
  have h : MeasurableSet ((fun w : ℕ → Bool => w 0) ⁻¹' {true}) :=
    (measurable_pi_apply 0) (measurableSet_singleton true)
  exact h

lemma prefixLaw_altSource (n : ℕ) (x : Fin n → Bool) :
    prefixLaw altSource n x = (if firstMoves n (alternating true) = x then 1 / 2 else 0) +
      if firstMoves n (alternating false) = x then 1 / 2 else 0 := by
  have hm : Measurable (firstMoves n) := by unfold firstMoves; fun_prop
  have hs : MeasurableSet {w | firstMoves n w = x} := hm (measurableSet_singleton x)
  rw [prefixLaw, altSource_real hs]
  simp [Set.indicator_apply]

lemma firstMoves_alternating_ne (n : ℕ) :
    firstMoves (n + 1) (alternating true) ≠ firstMoves (n + 1) (alternating false) := fun h => by
  simpa [firstMoves, alternating] using congrFun h 0

lemma wordEntropy_altSource (n : ℕ) : wordEntropy (prefixLaw altSource (n + 1)) = Real.log 2 := by
  have hne := firstMoves_alternating_ne n
  have h : ∀ x, Real.negMulLog (prefixLaw altSource (n + 1) x) =
      (if firstMoves (n + 1) (alternating true) = x then Real.log 2 / 2 else 0) +
        if firstMoves (n + 1) (alternating false) = x then Real.log 2 / 2 else 0 := fun x => by
    have h2 : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
      rw [Real.negMulLog, one_div, Real.log_inv]; ring
    rw [prefixLaw_altSource]
    by_cases ha : firstMoves (n + 1) (alternating true) = x
    · have hb : firstMoves (n + 1) (alternating false) ≠ x := fun hb => hne (ha.trans hb.symm)
      simp only [ha, hb, ite_true, ite_false, add_zero, h2]
    · by_cases hb : firstMoves (n + 1) (alternating false) = x
      · simp only [ha, hb, ite_true, ite_false, zero_add, h2]
      · simp [ha, hb]
  simp only [wordEntropy, h, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

/-- The alternating source belongs to `𝒜(1/2, 0)`. -/
theorem altSource_mem_sources : altSource ∈ sources (1 / 2) 0 := by
  refine ⟨inferInstance, ergodic_altSource, ?_, ?_⟩
  · rw [altSource_real measurableSet_first_down]
    simp [alternating]
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp only [wordEntropy_altSource]
    exact tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))

/-- The alternating source is not mixing. -/
theorem not_isMixing_altSource : ¬ IsMixing altSource := fun h => by
  have hE := measurableSet_first_down
  have h1 := h _ _ hE hE
  have hs : Measurable shift := by unfold shift; fun_prop
  have hit : ∀ j, shift^[2 * j] (alternating true) = alternating true := fun j => by
    rw [Function.iterate_mul]
    exact Function.iterate_fixed (by simp [shift_alternating]) j
  have h2 := h1.comp (tendsto_id.const_mul_atTop' (r := 2) (by norm_num))
  have h3 : ∀ j : ℕ, altSource.real ({w : ℕ → Bool | w 0 = true} ∩
      shift^[2 * j] ⁻¹' {w | w 0 = true}) = 1 / 2 := fun j => by
    rw [altSource_real (hE.inter ((hs.iterate _) hE))]
    have h5 : alternating true ∈ {w : ℕ → Bool | w 0 = true} := by simp [alternating]
    have h6 : alternating false ∉ {w : ℕ → Bool | w 0 = true} := by simp [alternating]
    have h7 : alternating true ∈ {w : ℕ → Bool | w 0 = true} ∩
        shift^[2 * j] ⁻¹' {w | w 0 = true} :=
      ⟨h5, by rw [Set.mem_preimage, hit]; exact h5⟩
    have h8 : alternating false ∉ {w : ℕ → Bool | w 0 = true} ∩
        shift^[2 * j] ⁻¹' {w | w 0 = true} := fun h' => h6 h'.1
    rw [Set.indicator_of_mem h7, Set.indicator_of_notMem h8]
    norm_num
  have h4 : altSource.real {w : ℕ → Bool | w 0 = true} = 1 / 2 := by
    rw [altSource_real hE]; simp [alternating]
  simp only [Function.comp_def, id, h3, h4] at h2
  have := tendsto_nhds_unique h2 tendsto_const_nhds
  norm_num at this

end

end OnePriceHistoryVersusEveryRisk
