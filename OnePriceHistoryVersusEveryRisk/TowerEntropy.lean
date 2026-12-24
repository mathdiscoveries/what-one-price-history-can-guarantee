/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.RotationTower

/-!
# Reading words along the tower

Every level of the tower over an arc carries a word of length `n + 1`, so that consecutive words
overlap in `n` letters. The first letters of the words met along an orbit form a stationary ergodic
history. Its windows of length `n + 1` are the words of the tower, and its entropy rate is zero.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable section

/-- The entropy of a word law with at most `N` words of nonzero mass is at most `log N`. -/
lemma wordEntropy_le_log {m : ℕ} {P : (Fin m → Bool) → ℝ} (hP : IsWordLaw P) {N : ℕ}
    (hN : (Finset.univ.filter fun x => P x ≠ 0).card ≤ N) : wordEntropy P ≤ Real.log N := by
  classical
  set A := Finset.univ.filter fun x => P x ≠ 0
  have hsum : ∑ x ∈ A, P x = 1 := by rw [Finset.sum_filter_ne_zero]; exact hP.2
  have hA : 0 < A.card := by
    rcases A.eq_empty_or_nonempty with h | h
    · rw [h] at hsum; simp at hsum
    · exact h.card_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hA.trans_le hN
  have h1 : wordEntropy P = ∑ x ∈ A, Real.negMulLog (P x) := by
    rw [wordEntropy]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
    have : P x = 0 := by simpa [A] using hx
    simp [this]
  have h2 : ∀ x ∈ A, Real.negMulLog (P x) - P x * Real.log N ≤ 1 / N - P x := by
    intro x hx
    have hx0 : 0 < P x := lt_of_le_of_ne (hP.1 x) (Ne.symm (by simpa [A] using hx))
    have h3 := Real.log_le_sub_one_of_pos (show 0 < 1 / (P x * N) by positivity)
    rw [one_div, Real.log_inv, Real.log_mul hx0.ne' hN0.ne'] at h3
    have h4 := mul_le_mul_of_nonneg_left h3 hx0.le
    have h5 : P x * ((P x * N)⁻¹ - 1) = 1 / N - P x := by field_simp
    rw [h5] at h4
    rw [Real.negMulLog]
    linarith
  have h3 := Finset.sum_le_sum h2
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, ← h1,
    Finset.sum_const, nsmul_eq_mul] at h3
  have h4 : (A.card : ℝ) * (1 / N) ≤ 1 := by
    rw [mul_one_div, div_le_one hN0]; exact_mod_cast hN
  linarith

variable {n ℓ : ℕ} (E : ℕ → Fin (ℓ + 1) → Fin (n + 1) → Bool) (a : ℕ → ℝ) (k : ℕ)

/-- The word at a point of the tower. -/
def towerWord (p : Fin (ℓ + 1) × UnitAddCircle) : Fin (n + 1) → Bool :=
  E (arcIndex a k (circleRep p.2)) p.1

/-- The history formed by the first letters of the words along the orbit of a point. -/
def towerHistory (p : Fin (ℓ + 1) × UnitAddCircle) : ℕ → Bool :=
  fun i => towerWord E a k (towerStep^[i] p) 0

lemma measurable_towerWord : Measurable (towerWord E a k) :=
  measurable_from_prod_countable_right fun r =>
    (measurable_of_countable fun i => E i r).comp
      ((measurable_arcIndex a k).comp measurable_circleRep)

lemma measurable_towerHistory : Measurable (towerHistory E a k) :=
  Measurable.of_eval fun i => (measurable_pi_apply (0 : Fin (n + 1))).comp
    ((measurable_towerWord E a k).comp (measurePreserving_towerStep.measurable.iterate i))

/-- The law of the history of a uniform point of the tower. -/
def towerSource : Measure (ℕ → Bool) := (towerLaw ℓ).map (towerHistory E a k)

instance : IsProbabilityMeasure (towerSource E a k) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_towerHistory E a k).aemeasurable).2 inferInstance

lemma ergodic_towerSource : Ergodic shift (towerSource E a k) := by
  refine (measurable_towerHistory E a k).measurePreserving (towerLaw ℓ)
    |>.ergodic_of_ergodic_semiconj ergodic_towerStep measurable_shift fun p => ?_
  funext i
  simp [towerHistory, shift, Function.iterate_succ_apply]

variable {E a k}

/-- The overlap rule: the first `n + 1` letters of the history are the word at the starting point. -/
lemma firstMoves_towerHistory
    (hE : ∀ p : Fin (ℓ + 1) × UnitAddCircle,
      (Fin.tail (towerWord E a k p) : Fin n → Bool) = Fin.init (towerWord E a k (towerStep p)))
    (p : Fin (ℓ + 1) × UnitAddCircle) :
    firstMoves (n + 1) (towerHistory E a k p) = towerWord E a k p := by
  have h : ∀ (i j : ℕ) (hij : i + j < n + 1) (p : Fin (ℓ + 1) × UnitAddCircle),
      towerWord E a k p ⟨i + j, hij⟩ = towerWord E a k (towerStep^[i] p) ⟨j, by omega⟩ := by
    intro i
    induction i with
    | zero => intro j hij p; simp
    | succ i ih =>
      intro j hij p
      have h1 := congrFun (hE p) ⟨i + j, by omega⟩
      simp only [Fin.tail, Fin.init] at h1
      have h2 : (⟨i + 1 + j, hij⟩ : Fin (n + 1)) = Fin.succ ⟨i + j, by omega⟩ := by
        ext; simp; omega
      rw [h2, h1, Function.iterate_succ_apply]
      exact ih j (by omega) (towerStep p)
  funext i
  have := h i 0 (by omega) p
  simp only [Nat.add_zero] at this
  exact this.symm

lemma prefixLaw_towerSource (ha : ∀ i, 0 ≤ a i) (h1 : ∑ i ∈ Finset.range k, a i = 1)
    (hE : ∀ p : Fin (ℓ + 1) × UnitAddCircle,
      (Fin.tail (towerWord E a k p) : Fin n → Bool) = Fin.init (towerWord E a k (towerStep p)))
    (x : Fin (n + 1) → Bool) :
    prefixLaw (towerSource E a k) (n + 1) x =
      ∑ i ∈ Finset.range k, a i * ((∑ r, if E i r = x then 1 else 0) / (ℓ + 1)) := by
  have hm : MeasurableSet {p | towerWord E a k p = x} :=
    measurable_towerWord E a k (measurableSet_singleton x)
  have e1 : prefixLaw (towerSource E a k) (n + 1) x =
      (towerLaw ℓ).real {p | towerWord E a k p = x} := by
    rw [prefixLaw, towerSource, map_measureReal_apply (measurable_towerHistory E a k)
      (measurableSet_firstMoves_eq _ x)]
    congr 1
    ext p
    change firstMoves (n + 1) (towerHistory E a k p) = x ↔ towerWord E a k p = x
    rw [firstMoves_towerHistory hE]
  have e2 := integral_indicator_const (μ := towerLaw ℓ) (1 : ℝ) hm
  rw [smul_eq_mul, mul_one] at e2
  rw [e1, ← e2, integral_towerLaw _ ((integrable_const _).indicator hm)]
  have e3 : ∀ r : Fin (ℓ + 1), ∫ y, ({p | towerWord E a k p = x} :
      Set (Fin (ℓ + 1) × UnitAddCircle)).indicator (fun _ => (1 : ℝ)) (r, y) =
      ∑ i ∈ Finset.range k, a i * if E i r = x then 1 else 0 := by
    intro r
    rw [← integral_arcIndex ha h1 fun i => if E i r = x then 1 else 0]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases h : E (arcIndex a k (circleRep y)) r = x <;>
      simp [Set.indicator, towerWord, h]
  simp_rw [e3]
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-! ## Entropy rate -/

lemma towerStep_iterate (r : Fin (ℓ + 1)) (i : ℕ) : ∃ (r' : Fin (ℓ + 1)) (c : ℕ), c ≤ i ∧
    ∀ y, towerStep^[i] (r, y) = (r', y + c • angle) := by
  induction i with
  | zero => exact ⟨r, 0, le_rfl, by simp⟩
  | succ i ih =>
    obtain ⟨r', c, hc, h⟩ := ih
    by_cases hr : r' = Fin.last ℓ
    · refine ⟨r' + 1, c + 1, by omega, fun y => ?_⟩
      rw [Function.iterate_succ_apply', h, towerStep, ite_eq_left hr, succ_nsmul, add_assoc]
    · refine ⟨r' + 1, c, by omega, fun y => ?_⟩
      rw [Function.iterate_succ_apply', h, towerStep, ite_eq_right hr]

lemma nsmul_angle (c : ℕ) : c • angle = ((Int.fract (c * √2 : ℝ) : ℝ) : UnitAddCircle) := by
  rw [Int.fract, AddCircle.coe_sub, angle, ← AddCircle.coe_nsmul, nsmul_eq_mul]
  have : (((⌊(c * √2 : ℝ)⌋ : ℤ) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_eq_zero_iff]; exact ⟨⌊(c * √2 : ℝ)⌋, by simp⟩
  rw [this, sub_zero]

/-- The cut points for the arcs met up to time `m`. -/
def cuts (a : ℕ → ℝ) (k m : ℕ) : Finset ℝ :=
  ((Finset.range m) ×ˢ (Finset.range k) ×ˢ (Finset.univ : Finset (Fin 3))).image fun t =>
    ![1 - Int.fract (t.1 * √2 : ℝ), arcStart a (t.2.1 + 1) - Int.fract (t.1 * √2 : ℝ),
      arcStart a (t.2.1 + 1) + 1 - Int.fract (t.1 * √2 : ℝ)] t.2.2

lemma card_cuts (a : ℕ → ℝ) (k m : ℕ) : (cuts a k m).card ≤ m * (k * 3) :=
  Finset.card_image_le.trans_eq (by simp)

lemma arcIndex_congr {m c : ℕ} (hc : c < m) {y y' : UnitAddCircle}
    (h : ∀ t ∈ cuts a k m, t < circleRep y ↔ t < circleRep y') :
    arcIndex a k (circleRep (y + c • angle)) = arcIndex a k (circleRep (y' + c • angle)) := by
  unfold arcIndex
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hmem : ∀ i : Fin 3, ![1 - Int.fract (c * √2 : ℝ),
      arcStart a (j + 1) - Int.fract (c * √2 : ℝ),
      arcStart a (j + 1) + 1 - Int.fract (c * √2 : ℝ)] i ∈ cuts a k m := fun i =>
    Finset.mem_image.2 ⟨(c, j, i), by simp [hc, Finset.mem_range.1 hj], rfl⟩
  have h0 := h _ (hmem 0)
  have h1 := h _ (hmem 1)
  have h2 := h _ (hmem 2)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2
  rw [nsmul_angle, circleRep_add y (Int.fract_nonneg _) (Int.fract_lt_one _),
    circleRep_add y' (Int.fract_nonneg _) (Int.fract_lt_one _)]
  by_cases hy : circleRep y ≤ 1 - Int.fract (c * √2 : ℝ)
  · have hy' : circleRep y' ≤ 1 - Int.fract (c * √2 : ℝ) :=
      not_lt.1 fun h => absurd (h0.2 h) (not_lt.2 hy)
    rw [ite_eq_left hy, ite_eq_left hy', ← sub_lt_iff_lt_add, ← sub_lt_iff_lt_add]
    exact h1
  · have hy' : ¬ circleRep y' ≤ 1 - Int.fract (c * √2 : ℝ) :=
      not_le.2 (h0.1 (not_le.1 hy))
    rw [ite_eq_right hy, ite_eq_right hy']
    constructor <;> intro h
    · linarith [h2.1 (by linarith)]
    · linarith [h2.2 (by linarith)]

/-- Points on the same level with equally many cut points below them have the same first `m`
letters. -/
lemma firstMoves_congr (m : ℕ) (r : Fin (ℓ + 1)) {y y' : UnitAddCircle}
    (h : ((cuts a k m).filter (· < circleRep y)).card =
      ((cuts a k m).filter (· < circleRep y')).card) :
    firstMoves m (towerHistory E a k (r, y)) = firstMoves m (towerHistory E a k (r, y')) := by
  wlog hle : circleRep y ≤ circleRep y' generalizing y y'
  · exact (this h.symm (not_le.1 hle).le).symm
  have hsub : (cuts a k m).filter (· < circleRep y) ⊆ (cuts a k m).filter (· < circleRep y') :=
    fun t ht => by
      simp only [Finset.mem_filter] at ht ⊢
      exact ⟨ht.1, ht.2.trans_le hle⟩
  have heq := Finset.eq_of_subset_of_card_le hsub h.ge
  have hiff : ∀ t ∈ cuts a k m, t < circleRep y ↔ t < circleRep y' := fun t ht => by
    have := Finset.ext_iff.1 heq t
    simpa [ht] using this
  funext i
  obtain ⟨r', c, hc, hs⟩ := towerStep_iterate r (i : ℕ)
  simp only [firstMoves, towerHistory, hs, towerWord]
  rw [arcIndex_congr (hc.trans_lt i.2) hiff]

lemma card_words_le (m : ℕ) :
    (Finset.univ.filter fun x => prefixLaw (towerSource E a k) m x ≠ 0).card ≤
      (ℓ + 1) * (m * (k * 3) + 1) := by
  classical
  have hex : ∀ x ∈ Finset.univ.filter (fun x => prefixLaw (towerSource E a k) m x ≠ 0),
      ∃ p, firstMoves m (towerHistory E a k p) = x := by
    intro x hx
    by_contra hne
    push Not at hne
    refine (Finset.mem_filter.1 hx).2 ?_
    rw [prefixLaw, towerSource, map_measureReal_apply (measurable_towerHistory E a k)
      (measurableSet_firstMoves_eq _ x)]
    have : towerHistory E a k ⁻¹' {w | firstMoves m w = x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.2 fun p hp => hne p hp
    simp [this]
  choose! p hp using hex
  have := Finset.card_le_card_of_injOn (t := (Finset.univ : Finset (Fin (ℓ + 1))) ×ˢ
    Finset.range (m * (k * 3) + 1))
    (fun x => ((p x).1, ((cuts a k m).filter (· < circleRep (p x).2)).card)) (fun x _ => by
      have := (Finset.card_filter_le (cuts a k m) (· < circleRep (p x).2)).trans (card_cuts a k m)
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_univ, Set.mem_univ, true_and,
        Finset.coe_range, Set.mem_Iio]
      omega) (fun x hx x' hx' h => by
      simp only [Prod.mk.injEq] at h
      rw [← hp x hx, ← hp x' hx']
      have h3 := firstMoves_congr (E := E) m (p x).1 h.2
      rw [Prod.mk.eta] at h3
      rw [h3, h.1])
  simpa using this

/-- The entropy rate of the tower history is zero. -/
lemma tendsto_entropy_towerSource :
    Tendsto (fun m : ℕ => wordEntropy (prefixLaw (towerSource E a k) m) / m) atTop (𝓝 0) := by
  set C : ℕ := (ℓ + 1) * (k * 3 + 1) with hC
  have hCpos : (0 : ℝ) < C := by positivity
  have hub : ∀ m : ℕ, 1 ≤ m → wordEntropy (prefixLaw (towerSource E a k) m) / m ≤
      Real.log C / m + Real.log m / m := by
    intro m hm
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
    rw [← add_div, ← Real.log_mul hCpos.ne' hm0.ne']
    refine div_le_div_of_nonneg_right ?_ hm0.le
    have h1 : (ℓ + 1) * (m * (k * 3) + 1) ≤ C * m := by rw [hC]; nlinarith [Nat.zero_le (ℓ * (k * 3))]
    have := wordEntropy_le_log (isWordLaw_prefixLaw m) ((card_words_le (E := E) (a := a) m).trans h1)
    simpa using this
  have hlb : ∀ m : ℕ, 0 ≤ wordEntropy (prefixLaw (towerSource E a k) m) / m := fun m =>
    div_nonneg (Finset.sum_nonneg fun x _ =>
      Real.negMulLog_nonneg (prefixLaw_nonneg _ _ _) (prefixLaw_le_one _ _)) (by positivity)
  have hlim : Tendsto (fun m : ℕ => Real.log C / m + Real.log m / m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => Real.log C / (m : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ)) atTop (𝓝 0) :=
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall hlb) (eventually_atTop.2 ⟨1, hub⟩)

end

end OnePriceHistoryVersusEveryRisk
