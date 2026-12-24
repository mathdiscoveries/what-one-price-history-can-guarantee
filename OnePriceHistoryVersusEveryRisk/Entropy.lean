/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.CondEntropy
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Conditional entropies of a stationary source

Chain rule, monotonicity and limit of the conditional entropies of a stationary source, independence at
the largest entropy rate, and the graph of its prefix laws.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {q H : ℝ} {μ : Measure (ℕ → Bool)}

lemma init_firstMoves (n : ℕ) (w : ℕ → Bool) :
    (Fin.init (firstMoves (n + 1) w) : Fin n → Bool) = firstMoves n w := rfl

lemma tail_firstMoves (n : ℕ) (w : ℕ → Bool) :
    (Fin.tail (firstMoves (n + 1) w) : Fin n → Bool) = firstMoves n (shift w) := rfl

lemma sum_init_prefixLaw [IsProbabilityMeasure μ] (n : ℕ) (u : Fin n → Bool) :
    (∑ x : Fin (n + 1) → Bool, if (Fin.init x : Fin n → Bool) = u then prefixLaw μ (n + 1) x else 0) =
      prefixLaw μ n u := by
  have h1 := integral_firstMoves (μ := μ) (n := n + 1)
    fun x => if (Fin.init x : Fin n → Bool) = u then 1 else 0
  have h2 := integral_firstMoves (μ := μ) (n := n) fun y => if y = u then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  refine h1.symm.trans (Eq.trans ?_ (h2.trans (by simp)))
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [init_firstMoves]; congr)

lemma integral_firstMoves_shift [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (n : ℕ)
    (f : (Fin n → Bool) → ℝ) :
    ∫ w, f (firstMoves n (shift w)) ∂μ = ∫ w, f (firstMoves n w) ∂μ := by
  have hm : Measurable fun w => f (firstMoves n w) :=
    (measurable_of_finite f).comp (measurable_firstMoves n)
  conv_rhs => rw [← hs.map_eq]
  rw [integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable]

lemma sum_tail_prefixLaw [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (n : ℕ)
    (u : Fin n → Bool) :
    (∑ x : Fin (n + 1) → Bool, if (Fin.tail x : Fin n → Bool) = u then prefixLaw μ (n + 1) x else 0) =
      prefixLaw μ n u := by
  have h1 := integral_firstMoves (μ := μ) (n := n + 1)
    fun x => if (Fin.tail x : Fin n → Bool) = u then 1 else 0
  have h2 := integral_firstMoves (μ := μ) (n := n) fun y => if y = u then 1 else 0
  have h3 := integral_firstMoves_shift hs n fun y => if y = u then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1 h2
  refine h1.symm.trans (Eq.trans ?_ (h3.trans (h2.trans (by simp))))
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only [tail_firstMoves]; congr)

lemma prefixLaw_snoc_add [IsProbabilityMeasure μ] (n : ℕ) (u : Fin n → Bool) :
    prefixLaw μ (n + 1) (Fin.snoc u true) + prefixLaw μ (n + 1) (Fin.snoc u false) =
      prefixLaw μ n u := by
  rw [← sum_init_eq, sum_init_prefixLaw]

lemma prefixLaw_cons_add [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (n : ℕ)
    (u : Fin n → Bool) :
    prefixLaw μ (n + 1) (Fin.cons true u) + prefixLaw μ (n + 1) (Fin.cons false u) =
      prefixLaw μ n u := by
  rw [← sum_tail_eq, sum_tail_prefixLaw hs]

/-- Chain rule: the conditional entropy of the last move is the increment of the block entropy. -/
lemma nextEntropy_prefixLaw [IsProbabilityMeasure μ] (n : ℕ) :
    nextEntropy (prefixLaw μ (n + 1)) =
      wordEntropy (prefixLaw μ (n + 1)) - wordEntropy (prefixLaw μ n) := by
  unfold nextEntropy
  congr 2
  funext u
  exact sum_init_prefixLaw n u

/-- For a stationary law the conditional entropy of the next move does not increase with the length of the
observed past. -/
lemma antitone_nextEntropy [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    Antitone fun n => nextEntropy (prefixLaw μ (n + 1)) := by
  refine antitone_nat_of_succ_le fun n => ?_
  have h := nextEntropy_le_tail (prefixLaw_nonneg μ (n + 2))
  have e : (fun y : Fin (n + 1) → Bool => prefixLaw μ (n + 2) (Fin.cons true y) +
      prefixLaw μ (n + 2) (Fin.cons false y)) = prefixLaw μ (n + 1) :=
    funext (prefixLaw_cons_add hs (n + 1))
  rwa [e] at h

lemma prefixLaw_zero [IsProbabilityMeasure μ] (x : Fin 0 → Bool) : prefixLaw μ 0 x = 1 := by
  rw [← sum_prefixLaw (μ := μ) 0, Fintype.sum_subsingleton _ x]

lemma wordEntropy_prefixLaw_zero [IsProbabilityMeasure μ] : wordEntropy (prefixLaw μ 0) = 0 := by
  simp [wordEntropy, prefixLaw_zero]

/-- The block entropy is the sum of the conditional entropies. -/
lemma wordEntropy_prefixLaw_eq_sum [IsProbabilityMeasure μ] (n : ℕ) :
    wordEntropy (prefixLaw μ n) = ∑ j ∈ Finset.range n, nextEntropy (prefixLaw μ (j + 1)) := by
  induction n with
  | zero => simp [wordEntropy_prefixLaw_zero]
  | succ n ih => rw [Finset.sum_range_succ, ← ih, nextEntropy_prefixLaw]; ring

/-- If the conditional entropies converge, the block entropies divided by the length converge to the same
limit. -/
lemma tendsto_wordEntropy_div [IsProbabilityMeasure μ] {L : ℝ}
    (h : Tendsto (fun n => nextEntropy (prefixLaw μ (n + 1))) atTop (𝓝 L)) :
    Tendsto (fun n : ℕ => wordEntropy (prefixLaw μ n) / n) atTop (𝓝 L) := by
  refine h.cesaro.congr fun n => ?_
  rw [wordEntropy_prefixLaw_eq_sum]
  ring

/-- The entropy rate of a stationary law exists: the conditional entropies converge. -/
lemma exists_tendsto_nextEntropy [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∃ L, Tendsto (fun n => nextEntropy (prefixLaw μ (n + 1))) atTop (𝓝 L) :=
  ⟨_, tendsto_atTop_ciInf (antitone_nextEntropy hs)
    ⟨0, by rintro _ ⟨n, rfl⟩; exact nextEntropy_nonneg (prefixLaw_nonneg μ _)⟩⟩

lemma tendsto_nextEntropy (h : μ ∈ sources q H) :
    Tendsto (fun n => nextEntropy (prefixLaw μ (n + 1))) atTop (𝓝 H) := by
  have := isProbabilityMeasure_of_mem h
  obtain ⟨L, hL⟩ := exists_tendsto_nextEntropy (measurePreserving_of_mem h)
  rwa [tendsto_nhds_unique h.2.2.2 (tendsto_wordEntropy_div hL)]

lemma le_nextEntropy (h : μ ∈ sources q H) (n : ℕ) : H ≤ nextEntropy (prefixLaw μ (n + 1)) := by
  have := isProbabilityMeasure_of_mem h
  exact (antitone_nextEntropy (measurePreserving_of_mem h)).le_of_tendsto (tendsto_nextEntropy h) n

lemma entropyRate_nonneg (h : μ ∈ sources q H) : 0 ≤ H :=
  ge_of_tendsto' (tendsto_nextEntropy h) fun _ => nextEntropy_nonneg (prefixLaw_nonneg μ _)

/-- The block entropy of a source is at least the length times the entropy rate. -/
lemma mul_le_wordEntropy (h : μ ∈ sources q H) (n : ℕ) : n * H ≤ wordEntropy (prefixLaw μ n) := by
  have := isProbabilityMeasure_of_mem h
  rw [wordEntropy_prefixLaw_eq_sum]
  calc (n : ℝ) * H = ∑ _j ∈ Finset.range n, H := by simp
    _ ≤ _ := Finset.sum_le_sum fun j _ => le_nextEntropy h j

/-- By stationarity the last move of every prefix has the down frequency of the first one. -/
lemma sum_prefixLaw_snoc_true [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (n : ℕ) :
    ∑ u : Fin n → Bool, prefixLaw μ (n + 1) (Fin.snoc u true) = μ.real {w | w 0 = true} := by
  have h := integral_firstMoves (μ := μ) (n := n + 1) fun x => if x (Fin.last n) = true then 1 else 0
  rw [sum_words_snoc] at h
  simp only [Fin.snoc_last, ite_true, mul_one, Bool.false_eq_true, ite_false, mul_zero, add_zero] at h
  rw [← h, ← measureReal_down_shift hs n]
  have e : (fun w : ℕ → Bool => if firstMoves (n + 1) w (Fin.last n) = true then (1 : ℝ) else 0) =
      ({w | w n = true} : Set (ℕ → Bool)).indicator fun _ => 1 := by
    funext w; simp only [firstMoves, Set.indicator, Set.mem_ofPred_eq]; congr
  rw [e, integral_indicator_const _ (measurableSet_down n)]
  simp

lemma entropyRate_le (h : μ ∈ sources q H) : H ≤ Real.binEntropy q := by
  have := isProbabilityMeasure_of_mem h
  have hs := measurePreserving_of_mem h
  refine (le_nextEntropy h 0).trans (le_of_eq ?_)
  let e : Fin 0 → Bool := fun _ => false
  rw [nextEntropy_eq_sum, Fintype.sum_subsingleton _ e]
  have h1 := sum_prefixLaw_snoc_true hs 0
  rw [Fintype.sum_subsingleton _ e, h.2.2.1] at h1
  have h2 := prefixLaw_snoc_add (μ := μ) 0 e
  rw [h1, prefixLaw_zero] at h2
  rw [h1, show prefixLaw μ (0 + 1) (Fin.snoc e false) = 1 - q by linarith, pairEntropy_one_sub]

/-- At the largest entropy rate the moves are independent. -/
lemma prefixLaw_eq_iidMass (h : μ ∈ sources q (Real.binEntropy q)) (n : ℕ) (x : Fin n → Bool) :
    prefixLaw μ n x = iidMass q x := by
  have := isProbabilityMeasure_of_mem h
  have hs := measurePreserving_of_mem h
  have hq : μ.real {w | w 0 = true} = q := h.2.2.1
  have hq0 : 0 ≤ q := hq ▸ measureReal_nonneg
  have hq1 : q ≤ 1 := hq ▸ measureReal_le_one
  have key : ∀ (n : ℕ) (u : Fin n → Bool),
      prefixLaw μ (n + 1) (Fin.snoc u true) = prefixLaw μ n u * q := by
    intro n u
    have hsum := sum_prefixLaw_snoc_true hs n
    rw [hq] at hsum
    have hnn := prefixLaw_nonneg μ (n + 1)
    have hadd := fun u => prefixLaw_snoc_add (μ := μ) n u
    have hone := sum_prefixLaw (μ := μ) n
    rcases hq0.eq_or_lt with h0 | h0
    · rw [← h0] at hsum ⊢
      rw [mul_zero]
      exact (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnn _).1 hsum u (Finset.mem_univ _)
    have hsum' : ∑ u : Fin n → Bool, prefixLaw μ (n + 1) (Fin.snoc u false) = 1 - q := by
      rw [← hone, ← hsum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun u _ => by rw [← hadd u]; ring
    rcases hq1.eq_or_lt with h1 | h1
    · rw [h1, sub_self] at hsum'
      have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnn _).1 hsum' u (Finset.mem_univ _)
      rw [h1, mul_one, ← hadd u, this, add_zero]
    have hle := le_nextEntropy h n
    rw [nextEntropy_eq_sum] at hle
    have hb : Real.binEntropy q = ∑ u : Fin n → Bool,
        (-prefixLaw μ (n + 1) (Fin.snoc u true) * Real.log q -
          prefixLaw μ (n + 1) (Fin.snoc u false) * Real.log (1 - q)) := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_neg_distrib, hsum,
        hsum']
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      unfold Real.negMulLog
      ring
    have hterm : ∀ u ∈ (Finset.univ : Finset (Fin n → Bool)), pairEntropy
        (prefixLaw μ (n + 1) (Fin.snoc u true)) (prefixLaw μ (n + 1) (Fin.snoc u false)) ≤
        -prefixLaw μ (n + 1) (Fin.snoc u true) * Real.log q -
          prefixLaw μ (n + 1) (Fin.snoc u false) * Real.log (1 - q) :=
      fun u _ => pairEntropy_le (hnn _) (hnn _) h0 h1
    have heq := (Finset.sum_eq_sum_iff_of_le hterm).1
      (le_antisymm (Finset.sum_le_sum hterm) (hb ▸ hle)) u (Finset.mem_univ _)
    rw [eq_of_pairEntropy_eq (hnn _) (hnn _) h0 h1 heq, hadd]
  induction n with
  | zero =>
    rw [prefixLaw_zero]; simp [iidMass_eq_prod]
  | succ n ih =>
    rw [← Fin.snoc_init_self x, iidMass_snoc, ← ih]
    cases x (Fin.last n) with
    | true => simpa [coinMass] using key n _
    | false =>
      have h1 := key n (Fin.init x)
      have h2 := prefixLaw_snoc_add (μ := μ) n (Fin.init x)
      simp only [coinMass, Bool.false_eq_true, ite_false]
      linear_combination h2 - h1

/-! ## The graph of a prefix law -/

lemma isBalanced_prefixLaw [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (n : ℕ) :
    IsBalanced (prefixLaw μ (n + 1)) := fun u => by
  rw [sum_init_prefixLaw, sum_tail_prefixLaw hs]

lemma firstMean_prefixLaw [IsProbabilityMeasure μ] (n : ℕ) :
    firstMean (prefixLaw μ (n + 1)) = μ.real {w | w 0 = true} := by
  have h := integral_firstMoves (μ := μ) (n := n + 1) fun x => if x 0 = true then 1 else 0
  have e : (fun w : ℕ → Bool => if firstMoves (n + 1) w 0 = true then (1 : ℝ) else 0) =
      ({w | w 0 = true} : Set (ℕ → Bool)).indicator fun _ => 1 := by
    funext w; simp only [firstMoves, Set.indicator, Set.mem_ofPred_eq]; congr
  rw [e, integral_indicator_const _ (measurableSet_down 0)] at h
  simp only [smul_eq_mul, mul_one, mul_ite, mul_zero] at h
  exact h.symm

/-- Almost every history shows only words of positive mass as its prefix. -/
lemma ae_prefixLaw_pos [IsProbabilityMeasure μ] (n : ℕ) :
    ∀ᵐ w ∂μ, 0 < prefixLaw μ n (firstMoves n w) := by
  have h : ∀ x : Fin n → Bool, ∀ᵐ w ∂μ, firstMoves n w = x → 0 < prefixLaw μ n x := by
    intro x
    rcases (prefixLaw_nonneg μ n x).eq_or_lt with h | h
    · have h0 : μ {w | firstMoves n w = x} = 0 := by
        have := h.symm
        rwa [prefixLaw, measureReal_eq_zero_iff] at this
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw hx
      exact absurd hx hw
    · exact Eventually.of_forall fun _ _ => h
  filter_upwards [ae_all_iff.2 h] with w hw using hw _ rfl

lemma prefixLaw_pos_of_init [IsProbabilityMeasure μ] {n : ℕ} {x : Fin (n + 1) → Bool}
    (hx : 0 < prefixLaw μ (n + 1) x) : 0 < prefixLaw μ n (Fin.init x) :=
  hx.trans_le (measureReal_mono fun w hw => by
    have hw : firstMoves (n + 1) w = x := hw
    change firstMoves n w = Fin.init x
    rw [← hw, init_firstMoves])

lemma prefixLaw_pos_of_tail [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) {n : ℕ}
    {x : Fin (n + 1) → Bool} (hx : 0 < prefixLaw μ (n + 1) x) :
    0 < prefixLaw μ n (Fin.tail x) := by
  rw [← sum_tail_prefixLaw hs]
  refine Finset.sum_pos' (fun y _ => by split_ifs <;> [exact prefixLaw_nonneg μ _ _; exact le_rfl])
    ⟨x, Finset.mem_univ _, by simpa using hx⟩

/-- Ergodicity makes the graph of every prefix law strongly connected. -/
lemma isStronglyConnected_prefixLaw [IsProbabilityMeasure μ] (hs : Ergodic shift μ) (n : ℕ) :
    IsStronglyConnected (prefixLaw μ (n + 1)) := by
  classical
  have hmp := hs.toMeasurePreserving
  have hpos : ∀ u : Fin n → Bool,
      (∃ w, HasEdge (prefixLaw μ (n + 1)) u w ∨ HasEdge (prefixLaw μ (n + 1)) w u) →
        0 < prefixLaw μ n u := by
    rintro u ⟨w, ⟨x, hx, rfl, -⟩ | ⟨x, hx, -, rfl⟩⟩
    · exact prefixLaw_pos_of_init hx
    · exact prefixLaw_pos_of_tail hmp hx
  intro u v hu hv
  let R : Set (Fin n → Bool) := {y | Relation.ReflTransGen (HasEdge (prefixLaw μ (n + 1))) u y}
  have hm : MeasurableSet (firstMoves n ⁻¹' R) := measurable_firstMoves n R.toFinite.measurableSet
  have hsub : (firstMoves n ⁻¹' R : Set (ℕ → Bool)) ≤ᵐ[μ] shift ⁻¹' (firstMoves n ⁻¹' R) := by
    filter_upwards [ae_prefixLaw_pos (μ := μ) (n + 1)] with w hw hwR
    exact Relation.ReflTransGen.tail hwR ⟨_, hw, rfl, rfl⟩
  have hcyl : ∀ y ∈ R, 0 < prefixLaw μ n y → 0 < μ (firstMoves n ⁻¹' R) := by
    intro y hy hpy
    refine lt_of_lt_of_le ?_ (measure_mono (fun w hw => ?_ : {w | firstMoves n w = y} ⊆ _))
    · exact pos_iff_ne_zero.2 fun h0 => hpy.ne' (by rw [prefixLaw, measureReal_eq_zero_iff]; exact h0)
    · have hw : firstMoves n w = y := hw
      change firstMoves n w ∈ R
      rwa [hw]
  have h0 : μ (firstMoves n ⁻¹' R) ≠ 0 := (hcyl u Relation.ReflTransGen.refl (hpos u hu)).ne'
  rcases hs.ae_empty_or_univ_of_ae_le_preimage' hm.nullMeasurableSet hsub (measure_ne_top _ _)
    with h | h
  · exact absurd (by simpa using measure_congr h) h0
  · by_contra hvR
    have hvR : v ∉ R := hvR
    have h1 : μ (firstMoves n ⁻¹' R)ᶜ = 0 := ae_iff.1 (Filter.eventuallyEqSet_univ.1 h)
    have h2 : μ {w | firstMoves n w = v} = 0 := measure_mono_null (fun w hw => by
      have hw : firstMoves n w = v := hw
      change firstMoves n w ∉ R
      rwa [hw]) h1
    exact (hpos v hv).ne' (by rw [prefixLaw, measureReal_eq_zero_iff]; exact h2)

/-- The prefix laws of a source in `𝒜(q,H)` are balanced probability laws with a strongly connected
graph, first mean `q` and conditional entropy at least `H`. -/
theorem prefixLaw_mem_windows (h : μ ∈ sources q H) (n : ℕ) :
    IsWordLaw (prefixLaw μ (n + 1)) ∧ IsBalanced (prefixLaw μ (n + 1)) ∧
      IsStronglyConnected (prefixLaw μ (n + 1)) ∧ firstMean (prefixLaw μ (n + 1)) = q ∧
      H ≤ nextEntropy (prefixLaw μ (n + 1)) := by
  have := isProbabilityMeasure_of_mem h
  exact ⟨isWordLaw_prefixLaw _, isBalanced_prefixLaw (measurePreserving_of_mem h) n,
    isStronglyConnected_prefixLaw h.2.1 n, (firstMean_prefixLaw n).trans h.2.2.1, le_nextEntropy h n⟩

end

end OnePriceHistoryVersusEveryRisk
