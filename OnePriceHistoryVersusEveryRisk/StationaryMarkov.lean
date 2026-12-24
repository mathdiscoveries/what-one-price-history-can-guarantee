/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.MarkovExtension

/-!
# Stationary Markov measures

A shift-invariant probability law with the Markov property of order at most `n` is ergodic if the graph
of its words of length `n + 1` is strongly connected, has the conditional entropy of such a word as its
entropy rate, and is mixing if every word of length `n + 1` has positive mass.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The mass of the first `k` moves of `w`. -/
def cylMass (μ : Measure (ℕ → Bool)) (k : ℕ) (w : ℕ → Bool) : ℝ := prefixLaw μ k (firstMoves k w)

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] {n : ℕ}

omit [IsProbabilityMeasure μ] in
lemma cylMass_nonneg (k : ℕ) (w : ℕ → Bool) : 0 ≤ cylMass μ k w := prefixLaw_nonneg _ _ _

omit [IsProbabilityMeasure μ] in
lemma cylMass_wordExt {k : ℕ} (x : Fin k → Bool) : cylMass μ k (wordExt x) = prefixLaw μ k x := by
  rw [cylMass, firstMoves_wordExt]

lemma cylMass_le_shift (hs : MeasurePreserving shift μ μ) (k m : ℕ) (w : ℕ → Bool) :
    cylMass μ (k + m) w ≤ cylMass μ k (shift^[m] w) := by
  unfold cylMass prefixLaw
  have hm := (measurableSet_firstMoves_eq k (firstMoves k (shift^[m] w)))
  have h : μ.real {w' | firstMoves k w' = firstMoves k (shift^[m] w)} =
      μ.real (shift^[m] ⁻¹' {w' | firstMoves k w' = firstMoves k (shift^[m] w)}) := by
    rw [measureReal_def, measureReal_def, (hs.iterate m).measure_preimage hm.nullMeasurableSet]
  rw [h]
  refine measureReal_mono fun w' hw' => ?_
  exact firstMoves_shift_iterate_congr (fun j hj => eq_of_firstMoves_eq hw' hj) le_rfl

lemma cylMass_antitone {k l : ℕ} (h : k ≤ l) (w : ℕ → Bool) : cylMass μ l w ≤ cylMass μ k w :=
  measureReal_mono fun _ hw' => firstMoves_eq_of_le h hw'

omit [IsProbabilityMeasure μ] in
lemma cylMass_markov (hM : IsMarkovOfOrder n μ) (m : ℕ) (w : ℕ → Bool) :
    cylMass μ (n + m + 1) w * cylMass μ n (shift^[m] w) =
      cylMass μ (n + m) w * cylMass μ (n + 1) (shift^[m] w) := hM m w

/-- The Markov property for a longer future: given the last `n` of the first `n + m` moves, the next
`j` moves do not depend on the earlier ones. -/
lemma cylMass_markov_add (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ) (m j : ℕ)
    (w : ℕ → Bool) :
    cylMass μ (n + m + j) w * cylMass μ n (shift^[m] w) =
      cylMass μ (n + m) w * cylMass μ (n + j) (shift^[m] w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h1 := cylMass_markov hM (m + j) w
    have h2 := cylMass_markov hM j (shift^[m] w)
    have e : shift^[j] (shift^[m] w) = shift^[m + j] w := by
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [e] at h2
    rw [show n + (m + j) = n + m + j by omega] at h1
    rcases (cylMass_nonneg (μ := μ) n (shift^[m + j] w)).eq_or_lt with h0 | h0
    · have h3 := cylMass_le_shift hs n (m + j) w
      have h4 := cylMass_le_shift hs n j (shift^[m] w)
      rw [e, ← h0] at h4
      rw [← h0] at h3
      have h5 : cylMass μ (n + m + (j + 1)) w = 0 :=
        le_antisymm ((cylMass_antitone (by omega) w).trans h3) (cylMass_nonneg _ _)
      have h6 : cylMass μ (n + (j + 1)) (shift^[m] w) = 0 :=
        le_antisymm ((cylMass_antitone (by omega) _).trans h4) (cylMass_nonneg _ _)
      rw [h5, h6]; ring
    · refine mul_right_cancel₀ h0.ne' ?_
      change cylMass μ (n + m + j + 1) w * _ * _ = _ * cylMass μ (n + j + 1) (shift^[m] w) * _
      linear_combination cylMass μ n (shift^[m] w) * h1 +
        cylMass μ (n + 1) (shift^[m + j] w) * ih - cylMass μ (n + m) w * h2

/-- The Markov property for every event of the future. -/
lemma markov_inter (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ) (m : ℕ)
    (w : ℕ → Bool) {B : Set (ℕ → Bool)} (hB : MeasurableSet B) :
    μ.real ({v | firstMoves (n + m) v = firstMoves (n + m) w} ∩ shift^[m] ⁻¹' B) *
        cylMass μ n (shift^[m] w) =
      cylMass μ (n + m) w *
        μ.real ({v | firstMoves n v = firstMoves n (shift^[m] w)} ∩ B) := by
  set C : Set (ℕ → Bool) := {v | firstMoves (n + m) v = firstMoves (n + m) w} with hC
  set D : Set (ℕ → Bool) := {v | firstMoves n v = firstMoves n (shift^[m] w)} with hD
  have hmC : MeasurableSet C := measurableSet_firstMoves_eq _ _
  have hms := measurable_shift.iterate m
  let ρ₁ : Measure (ℕ → Bool) :=
    ENNReal.ofReal (cylMass μ n (shift^[m] w)) • (μ.restrict C).map shift^[m]
  let ρ₂ : Measure (ℕ → Bool) := ENNReal.ofReal (cylMass μ (n + m) w) • μ.restrict D
  have h1 : ∀ E : Set (ℕ → Bool), MeasurableSet E →
      (ρ₁ E).toReal = cylMass μ n (shift^[m] w) * μ.real (C ∩ shift^[m] ⁻¹' E) := by
    intro E hE
    simp only [ρ₁, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (cylMass_nonneg _ _), Measure.map_apply hms hE,
      Measure.restrict_apply (hms hE), Set.inter_comm]
    rfl
  have h2 : ∀ E : Set (ℕ → Bool), MeasurableSet E →
      (ρ₂ E).toReal = cylMass μ (n + m) w * μ.real (D ∩ E) := by
    intro E hE
    simp only [ρ₂, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul]
    rw [ENNReal.toReal_ofReal (cylMass_nonneg _ _), Measure.restrict_apply hE, Set.inter_comm]
    rfl
  have hf1 : IsFiniteMeasure ρ₁ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hf2 : IsFiniteMeasure ρ₂ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have key : ρ₁ = ρ₂ := by
    refine measure_ext_firstMoves n fun k hk x => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmx := measurableSet_firstMoves_eq (n + j) x
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), h1 _ hmx,
      h2 _ hmx]
    by_cases hx : firstMoves n (wordExt x) = firstMoves n (shift^[m] w)
    · let w' : ℕ → Bool := fun i => if i < m then w i else wordExt x (i - m)
      have hs' : shift^[m] w' = wordExt x := by
        funext i; rw [shift_iterate]; simp [w']
      have hw' : firstMoves (n + m) w' = firstMoves (n + m) w := by
        refine firstMoves_eq_of_agree fun i hi => ?_
        by_cases h : i < m
        · simp [w', h]
        · have h3 := eq_of_firstMoves_eq hx (show i - m < n by omega)
          rw [shift_iterate, Nat.sub_add_cancel (by omega)] at h3
          simp [w', h, h3]
      have e1 : C ∩ shift^[m] ⁻¹' {v | firstMoves (n + j) v = x} =
          {v | firstMoves (n + m + j) v = firstMoves (n + m + j) w'} := by
        ext v
        constructor
        · rintro ⟨hv1, hv2⟩
          refine firstMoves_eq_of_agree fun i hi => ?_
          by_cases h : i < n + m
          · exact (eq_of_firstMoves_eq hv1 h).trans (eq_of_firstMoves_eq hw' h).symm
          · have hv2 : firstMoves (n + j) (shift^[m] v) = x := hv2
            have h3 := eq_of_firstMoves_eq (hv2.trans (firstMoves_wordExt x).symm)
              (show i - m < n + j by omega)
            rw [shift_iterate, Nat.sub_add_cancel (by omega)] at h3
            simp [w', show ¬ i < m by omega, h3]
        · intro hv
          have hv : firstMoves (n + m + j) v = firstMoves (n + m + j) w' := hv
          refine ⟨(firstMoves_eq_of_le (by omega) hv).trans hw', ?_⟩
          change firstMoves (n + j) (shift^[m] v) = x
          rw [firstMoves_shift_iterate_congr (fun i hi => eq_of_firstMoves_eq hv hi)
            (show n + j + m ≤ n + m + j by omega), hs', firstMoves_wordExt]
      have e2 : D ∩ {v | firstMoves (n + j) v = x} = {v | firstMoves (n + j) v = x} := by
        refine Set.inter_eq_right.2 fun v hv => ?_
        have hv : firstMoves (n + j) v = x := hv
        exact (firstMoves_eq_of_le (Nat.le_add_right n j)
          (hv.trans (firstMoves_wordExt x).symm)).trans hx
      have h3 := cylMass_markov_add hs hM m j w'
      rw [hs', cylMass_wordExt] at h3
      have h4 : cylMass μ n (wordExt x) = cylMass μ n (shift^[m] w) := by
        unfold cylMass; rw [hx]
      have h5 : cylMass μ (n + m) w' = cylMass μ (n + m) w := by unfold cylMass; rw [hw']
      rw [h4, h5] at h3
      rw [e1, e2, mul_comm]
      exact h3
    · have e1 : C ∩ shift^[m] ⁻¹' {v | firstMoves (n + j) v = x} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun v ⟨hv1, hv2⟩ => hx ?_
        have hv2 : firstMoves (n + j) (shift^[m] v) = x := hv2
        rw [← firstMoves_shift_iterate_congr (fun i hi => eq_of_firstMoves_eq hv1 hi) le_rfl]
        exact (firstMoves_eq_of_le (Nat.le_add_right n j)
          (hv2.trans (firstMoves_wordExt x).symm)).symm
      have e2 : D ∩ {v | firstMoves (n + j) v = x} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun v ⟨hv1, hv2⟩ => hx ?_
        have hv1 : firstMoves n v = _ := hv1
        have hv2 : firstMoves (n + j) v = x := hv2
        rw [← hv1]
        exact (firstMoves_eq_of_le (Nat.le_add_right n j)
          (hv2.trans (firstMoves_wordExt x).symm)).symm
      rw [e1, e2]; simp
  have := congrArg (fun ρ : Measure (ℕ → Bool) => (ρ B).toReal) key
  simp only [h1 B hB, h2 B hB] at this
  rw [mul_comm, this]

/-- A word has positive mass as soon as all its subwords of length `n + 1` do. -/
lemma cylMass_pos_of_subwords (hM : IsMarkovOfOrder n μ)
    (w : ℕ → Bool) (j : ℕ) (h : ∀ i ≤ j, 0 < cylMass μ (n + 1) (shift^[i] w)) :
    0 < cylMass μ (n + j + 1) w := by
  induction j with
  | zero => exact h 0 le_rfl
  | succ j ih =>
    have h1 := cylMass_markov hM (j + 1) w
    have h2 := h (j + 1) le_rfl
    have h3 : 0 < cylMass μ n (shift^[j + 1] w) :=
      h2.trans_le (cylMass_antitone (Nat.le_succ n) _)
    have h4 := ih fun i hi => h i (by omega)
    have h5 : 0 < cylMass μ (n + (j + 1) + 1) w * cylMass μ n (shift^[j + 1] w) := by
      rw [h1]; exact mul_pos h4 h2
    exact (pos_iff_pos_of_mul_pos h5).2 h3

/-- The conditional entropies of a stationary Markov law are constant from order `n` on. -/
lemma nextEntropy_markov (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ) (m : ℕ) :
    nextEntropy (prefixLaw μ (n + m + 1)) = nextEntropy (prefixLaw μ (n + 1)) := by
  let φ : (Fin n → Bool) → ℝ := fun s =>
    pairEntropy (prefixLaw μ (n + 1) (Fin.snoc s true)) (prefixLaw μ (n + 1) (Fin.snoc s false)) /
      prefixLaw μ n s
  have hterm : ∀ (x : Fin (n + m) → Bool),
      pairEntropy (prefixLaw μ (n + m + 1) (Fin.snoc x true))
        (prefixLaw μ (n + m + 1) (Fin.snoc x false)) =
      prefixLaw μ (n + m) x * φ (firstMoves n (shift^[m] (wordExt x))) := by
    intro x
    set s := firstMoves n (shift^[m] (wordExt x)) with hs'
    have hb : ∀ b, prefixLaw μ (n + m + 1) (Fin.snoc x b) * prefixLaw μ n s =
        prefixLaw μ (n + m) x * prefixLaw μ (n + 1) (Fin.snoc s b) := by
      intro b
      have h := hM m (wordExt (Fin.snoc x b : Fin (n + m + 1) → Bool))
      have hag : ∀ j < n + m, wordExt (Fin.snoc x b : Fin (n + m + 1) → Bool) j = wordExt x j :=
        fun j hj => wordExt_snoc_of_lt x b hj
      rw [firstMoves_wordExt, firstMoves_eq_of_agree hag, firstMoves_wordExt,
        firstMoves_shift_iterate_congr hag le_rfl, firstMoves_succ_eq_snoc,
        firstMoves_shift_iterate_congr hag le_rfl, shift_iterate, wordExt_snoc_last] at h
      exact h
    rcases (prefixLaw_nonneg μ n s).eq_or_lt with h0 | h0
    · have h1 : prefixLaw μ (n + m) x = 0 := by
        have := cylMass_le_shift hs n m (wordExt x)
        rw [cylMass_wordExt, cylMass, ← hs', ← h0] at this
        exact le_antisymm this (prefixLaw_nonneg _ _ _)
      have h2 := prefixLaw_snoc_add (μ := μ) (n + m) x
      have h3 := prefixLaw_nonneg μ (n + m + 1) (Fin.snoc x true)
      have h4 := prefixLaw_nonneg μ (n + m + 1) (Fin.snoc x false)
      rw [h1, show prefixLaw μ (n + m + 1) (Fin.snoc x true) = 0 by linarith, pairEntropy_zero_left,
        zero_mul]
    · have h1 : ∀ b, prefixLaw μ (n + m + 1) (Fin.snoc x b) =
          prefixLaw μ (n + m) x / prefixLaw μ n s * prefixLaw μ (n + 1) (Fin.snoc s b) := by
        intro b; have := hb b; field_simp; linarith
      rw [h1, h1, pairEntropy_mul]
      simp only [φ]; ring
  rw [nextEntropy_eq_sum, Finset.sum_congr rfl fun x _ => hterm x]
  have h1 := integral_firstMoves (μ := μ) (n := n + m)
    fun x => φ (firstMoves n (shift^[m] (wordExt x)))
  have h2 := integral_firstMoves (μ := μ) (n := n) φ
  have hm : Measurable fun w => φ (firstMoves n w) :=
    (measurable_of_finite φ).comp (measurable_firstMoves n)
  have h3 : ∫ w, φ (firstMoves n (shift^[m] w)) ∂μ = ∫ w, φ (firstMoves n w) ∂μ := by
    conv_rhs => rw [← (hs.iterate m).map_eq]
    rw [integral_map (hs.iterate m).measurable.aemeasurable hm.aestronglyMeasurable]
  have h4 : (fun w => φ (firstMoves n (shift^[m] (wordExt (firstMoves (n + m) w))))) =
      fun w => φ (firstMoves n (shift^[m] w)) := by
    funext w
    rw [firstMoves_shift_iterate_congr (fun j hj => eq_of_firstMoves_eq
      (firstMoves_wordExt (firstMoves (n + m) w)) hj) le_rfl]
  rw [← h1, h4, h3, h2, nextEntropy_eq_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rcases (prefixLaw_nonneg μ n s).eq_or_lt with h0 | h0
  · have h2 := prefixLaw_snoc_add (μ := μ) n s
    have h3 := prefixLaw_nonneg μ (n + 1) (Fin.snoc s true)
    have h4 := prefixLaw_nonneg μ (n + 1) (Fin.snoc s false)
    rw [← h0, show prefixLaw μ (n + 1) (Fin.snoc s true) = 0 by linarith, pairEntropy_zero_left,
      zero_mul]
  · simp only [φ]; field_simp

/-- The entropy rate of a stationary Markov law of order at most `n`. -/
lemma tendsto_wordEntropy_markov (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ) :
    Tendsto (fun k : ℕ => wordEntropy (prefixLaw μ k) / k) atTop
      (𝓝 (nextEntropy (prefixLaw μ (n + 1)))) := by
  refine tendsto_wordEntropy_div (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact (nextEntropy_markov hs hM m).symm

end

end OnePriceHistoryVersusEveryRisk
