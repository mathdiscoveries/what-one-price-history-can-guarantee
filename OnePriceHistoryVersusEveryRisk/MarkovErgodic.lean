/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.StationaryMarkov

/-!
# Ergodicity and mixing of stationary Markov measures

A stationary Markov measure of order at most `n` is ergodic if the graph of its words of length `n + 1`
is strongly connected, and mixing if all these words have positive mass.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] {n : ℕ}

omit [IsProbabilityMeasure μ] in
lemma cylMass_eq (k : ℕ) (w : ℕ → Bool) :
    cylMass μ k w = μ.real {v | firstMoves k v = firstMoves k w} := rfl

/-- Splitting a prefix event by the next move. -/
lemma measureReal_split_snoc (k : ℕ) (u : Fin k → Bool) {G : Set (ℕ → Bool)} (hG : MeasurableSet G) :
    μ.real ({w | firstMoves k w = u} ∩ G) =
      μ.real ({w | firstMoves (k + 1) w = Fin.snoc u true} ∩ G) +
        μ.real ({w | firstMoves (k + 1) w = Fin.snoc u false} ∩ G) := by
  have hm := measurableSet_firstMoves_eq (k + 1) (Fin.snoc u false : Fin (k + 1) → Bool)
  rw [← measureReal_union _ (hm.inter hG)]
  · congr 1
    ext w
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_ofPred_eq, firstMoves_succ_eq_snoc]
    have h : ∀ b, (Fin.snoc (firstMoves k w) (w k) : Fin (k + 1) → Bool) = Fin.snoc u b ↔
        firstMoves k w = u ∧ w k = b := by
      intro b
      constructor
      · intro h
        exact ⟨by simpa using congrArg Fin.init h, by simpa using congrFun h (Fin.last k)⟩
      · rintro ⟨h1, h2⟩; rw [h1, h2]
    rw [h, h]
    cases w k <;> simp
  · refine Set.disjoint_left.2 fun w hw hw' => ?_
    have h1 : firstMoves (k + 1) w = Fin.snoc u true := hw.1
    have h2 : firstMoves (k + 1) w = Fin.snoc u false := hw'.1
    have := congrFun (h1.symm.trans h2) (Fin.last k)
    simp at this

/-- **Finite irreducible chains are ergodic.** The proof uses the maximum principle for the harmonic
function `u ↦ μ(A | first n moves = u)` of an invariant event `A`. Periodic chains are included. -/
theorem ergodic_of_markov (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ)
    (hc : IsStronglyConnected (prefixLaw μ (n + 1))) : Ergodic shift μ := by
  classical
  refine ⟨hs, ⟨fun s hs' hinv' => ?_⟩⟩
  obtain ⟨A, -, hA, hst⟩ := hs'.exists_measurable_subset_ae_eq
  have hinv : shift ⁻¹' A =ᵐ[μ] A :=
    (hs.quasiMeasurePreserving.preimage_ae_eq hst).trans (hinv'.trans hst.symm)
  let g : (Fin n → Bool) → ℝ := fun u => μ.real ({w | firstMoves n w = u} ∩ A) / prefixLaw μ n u
  have hinvm : ∀ m, shift^[m] ⁻¹' A =ᵐ[μ] A := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact (hs.quasiMeasurePreserving.preimage_ae_eq ih).trans hinv
  have hinvC : ∀ m (C : Set (ℕ → Bool)), μ.real (C ∩ shift^[m] ⁻¹' A) = μ.real (C ∩ A) := by
    intro m C
    refine measureReal_congr ?_
    filter_upwards [eventuallyEqSet_iff.1 (hinvm m)] with w hw
    exact propext (and_congr_right fun _ => hw)
  -- the Markov property for the invariant event
  have hmk : ∀ m w, μ.real ({v | firstMoves (n + m) v = firstMoves (n + m) w} ∩ A) =
      cylMass μ (n + m) w * g (firstMoves n (shift^[m] w)) := by
    intro m w
    have h := markov_inter hs hM m w hA
    rw [hinvC] at h
    rcases (cylMass_nonneg (μ := μ) n (shift^[m] w)).eq_or_lt with h0 | h0
    · have h1 : cylMass μ (n + m) w = 0 :=
        le_antisymm (h0 ▸ cylMass_le_shift hs n m w) (cylMass_nonneg _ _)
      rw [h1, zero_mul]
      refine le_antisymm ?_ measureReal_nonneg
      rw [← h1]
      exact measureReal_mono Set.inter_subset_left
    · have h2 : g (firstMoves n (shift^[m] w)) = μ.real ({v | firstMoves n v =
          firstMoves n (shift^[m] w)} ∩ A) / cylMass μ n (shift^[m] w) := rfl
      rw [h2]; field_simp; exact h
  have hV : (Finset.univ.filter fun u : Fin n → Bool => 0 < prefixLaw μ n u).Nonempty := by
    by_contra h
    have h' : ∀ u : Fin n → Bool, prefixLaw μ n u = 0 := by
      intro u
      by_contra hu
      exact h ⟨u, by simpa using lt_of_le_of_ne (prefixLaw_nonneg μ n u) (Ne.symm hu)⟩
    have := sum_prefixLaw (μ := μ) n
    simp [h'] at this
  obtain ⟨u₀, hu₀, hmax⟩ := Finset.exists_max_image _ g hV
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₀ hmax
  have hstep : ∀ u v, HasEdge (prefixLaw μ (n + 1)) u v → g u = g u₀ → g v = g u₀ := by
    rintro _ _ ⟨x, hx, rfl, rfl⟩ hu
    set u : Fin n → Bool := Fin.init x with hu'
    have hup : 0 < prefixLaw μ n u := prefixLaw_pos_of_init hx
    have h1 : ∀ b, μ.real ({w | firstMoves (n + 1) w = Fin.snoc u b} ∩ A) =
        prefixLaw μ (n + 1) (Fin.snoc u b) * g (Fin.tail (Fin.snoc u b : Fin (n + 1) → Bool)) := by
      intro b
      have h := hmk 1 (wordExt (Fin.snoc u b : Fin (n + 1) → Bool))
      rw [cylMass_wordExt, firstMoves_wordExt] at h
      rw [h, Function.iterate_one, ← tail_firstMoves, firstMoves_wordExt]
    have h2 : ∀ b, prefixLaw μ (n + 1) (Fin.snoc u b) *
        g (Fin.tail (Fin.snoc u b : Fin (n + 1) → Bool)) ≤
        prefixLaw μ (n + 1) (Fin.snoc u b) * g u₀ := by
      intro b
      rcases (prefixLaw_nonneg μ (n + 1) (Fin.snoc u b)).eq_or_lt with h0 | h0
      · rw [← h0, zero_mul, zero_mul]
      · exact mul_le_mul_of_nonneg_left (hmax _ (prefixLaw_pos_of_tail hs h0)) h0.le
    have h3 := measureReal_split_snoc (μ := μ) n u hA
    rw [h1, h1] at h3
    have h4 : μ.real ({w | firstMoves n w = u} ∩ A) = prefixLaw μ n u * g u₀ := by
      rw [← hu]; simp only [g]; field_simp
    have h5 := prefixLaw_snoc_add (μ := μ) n u
    rw [h4, ← h5, add_mul] at h3
    have h6 : ∀ b, prefixLaw μ (n + 1) (Fin.snoc u b) *
        g (Fin.tail (Fin.snoc u b : Fin (n + 1) → Bool)) =
        prefixLaw μ (n + 1) (Fin.snoc u b) * g u₀ := by
      have ht := h2 true
      have hf := h2 false
      intro b
      cases b <;> linarith
    have h7 := h6 (x (Fin.last n))
    rw [hu', Fin.snoc_init_self] at h7
    exact mul_left_cancel₀ hx.ne' h7
  have hedge : ∀ u : Fin n → Bool, 0 < prefixLaw μ n u →
      ∃ w, HasEdge (prefixLaw μ (n + 1)) u w ∨ HasEdge (prefixLaw μ (n + 1)) w u := by
    intro u hu
    have h := prefixLaw_snoc_add (μ := μ) n u
    have h' : 0 < prefixLaw μ (n + 1) (Fin.snoc u true) ∨
        0 < prefixLaw μ (n + 1) (Fin.snoc u false) := by
      by_contra hcon
      push Not at hcon
      linarith [hcon.1, hcon.2]
    rcases h' with h' | h' <;> exact ⟨_, .inl ⟨_, h', Fin.init_snoc _ _, rfl⟩⟩
  have hall : ∀ v : Fin n → Bool, 0 < prefixLaw μ n v → g v = g u₀ := by
    intro v hv
    have := hc u₀ v (hedge _ hu₀) (hedge _ hv)
    clear hv
    induction this with
    | refl => rfl
    | tail _ h ih => exact hstep _ _ h ih
  set c := g u₀ with hcdef
  have hc0 : 0 ≤ c := div_nonneg measureReal_nonneg (prefixLaw_nonneg _ _ _)
  have hmeas : μ.restrict A = ENNReal.ofReal c • μ := by
    have hf : IsFiniteMeasure (ENNReal.ofReal c • μ) := Measure.smul_finite _ ENNReal.ofReal_ne_top
    refine measure_ext_firstMoves n fun k hk x => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hmx := measurableSet_firstMoves_eq (n + m) x
    rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
      Measure.restrict_apply hmx, Measure.coe_smul, Pi.smul_apply, smul_eq_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hc0]
    have h := hmk m (wordExt x)
    rw [firstMoves_wordExt, cylMass_wordExt] at h
    refine h.trans ?_
    rcases (prefixLaw_nonneg μ (n + m) x).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]
      change 0 = c * prefixLaw μ (n + m) x
      rw [← h0, mul_zero]
    · rw [hall, mul_comm]
      · rfl
      · refine h0.trans_le ?_
        have := cylMass_le_shift hs n m (wordExt x)
        rwa [cylMass_wordExt] at this
  have h1 := congrArg (fun ρ : Measure (ℕ → Bool) => (ρ Set.univ).toReal) hmeas
  have h2 := congrArg (fun ρ : Measure (ℕ → Bool) => (ρ A).toReal) hmeas
  simp only [Measure.restrict_apply_univ, Measure.coe_smul, Pi.smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0, measure_univ, mul_one,
    Measure.restrict_apply_self] at h1 h2
  rw [h1] at h2
  have h01 : c = 0 ∨ c = 1 := by
    have : c * (c - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rw [eventuallyEmptyOrUniv_iff]
  rcases h01 with h | h
  · refine .inr ?_
    rw [h, ENNReal.toReal_eq_zero_iff] at h1
    have h0 := h1.resolve_right (measure_ne_top _ _)
    filter_upwards [eventuallyEqSet_iff.1 hst, measure_eq_zero_iff_ae_notMem.1 h0] with w hw hn
    exact fun hs => hn (hw.2 hs)
  · refine .inl ?_
    rw [h, ENNReal.toReal_eq_one_iff] at h1
    have h0 : ∀ᵐ w ∂μ, w ∈ A := (mem_ae_iff_prob_eq_one hA).2 h1
    filter_upwards [eventuallyEqSet_iff.1 hst, h0] with w hw hn
    exact hw.1 hn

/-- **Sources from Markov laws.** A stationary Markov law of order at most `n` whose graph of words of
length `n + 1` is strongly connected is a source, with the conditional entropy of the last letter of
these words as its entropy rate. -/
theorem markov_mem_sources (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ)
    (hc : IsStronglyConnected (prefixLaw μ (n + 1))) :
    μ ∈ sources (firstMean (prefixLaw μ (n + 1))) (nextEntropy (prefixLaw μ (n + 1))) :=
  ⟨inferInstance, ergodic_of_markov hs hM hc, (firstMean_prefixLaw n).symm,
    tendsto_wordEntropy_markov hs hM⟩

/-- **Positive transitions give mixing.** The probability of a future event given the first `n` moves
forgets these moves at a geometric rate. -/
theorem isMixing_of_markov_pos (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ)
    (hpos : ∀ x : Fin (n + 1) → Bool, 0 < prefixLaw μ (n + 1) x) : IsMixing μ := by
  classical
  have hposall : ∀ j w, 0 < cylMass μ (n + j) w := by
    intro j w
    exact (cylMass_pos_of_subwords hM w j fun i _ => hpos _).trans_le
      (cylMass_antitone (by omega) w)
  have hp : ∀ u : Fin n → Bool, 0 < prefixLaw μ n u := fun u => by
    have := hposall 0 (wordExt u)
    rwa [show cylMass μ (n + 0) (wordExt u) = prefixLaw μ n u from cylMass_wordExt u] at this
  refine isMixing_of_prefix hs n fun k hk x F hF => ?_
  have hmF : ∀ j, MeasurableSet (shift^[j] ⁻¹' F) := fun j => (measurable_shift.iterate j) hF
  let f : ℕ → (Fin n → Bool) → ℝ := fun j u =>
    μ.real ({w | firstMoves n w = u} ∩ shift^[j] ⁻¹' F) / prefixLaw μ n u
  have hf0 : ∀ j u, 0 ≤ f j u := fun j u => div_nonneg measureReal_nonneg (hp u).le
  have hf1 : ∀ j u, f j u ≤ 1 := fun j u =>
    (div_le_one (hp u)).2 (measureReal_mono Set.inter_subset_left)
  have hmul : ∀ j u, μ.real ({w | firstMoves n w = u} ∩ shift^[j] ⁻¹' F) = prefixLaw μ n u * f j u :=
    fun j u => by have := (hp u).ne'; simp only [f]; field_simp
  have hmk : ∀ m j w, μ.real ({v | firstMoves (n + m) v = firstMoves (n + m) w} ∩
      shift^[m + j] ⁻¹' F) = cylMass μ (n + m) w * f j (firstMoves n (shift^[m] w)) := by
    intro m j w
    have h := markov_inter hs hM m w (hmF j)
    rw [← Set.preimage_comp, ← Function.iterate_add, Nat.add_comm j m, hmul] at h
    refine mul_right_cancel₀ (hp (firstMoves n (shift^[m] w))).ne' ?_
    refine h.trans ?_
    ring
  -- one step of length `n` as an average over the words of length `n + n`
  have hsplit : ∀ j u, prefixLaw μ n u * f (n + j) u = ∑ x : Fin (n + n) → Bool,
      if firstMoves n (wordExt x) = u then
        prefixLaw μ (n + n) x * f j (firstMoves n (shift^[n] (wordExt x))) else 0 := by
    intro j u
    rw [← hmul]
    have h1 := measure_preimage_firstMoves_inter μ (n + n) Finset.univ
      ((measurableSet_firstMoves_eq n u).inter (hmF (n + j)))
    simp only [Finset.coe_univ, Set.preimage_univ, Set.univ_inter] at h1
    rw [measureReal_def, h1, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs with hx
    · have h2 := hmk n j (wordExt x)
      rw [cylMass_wordExt, firstMoves_wordExt] at h2
      rw [← h2, measureReal_def]
      congr 2
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h3, -, h4⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩
        exact ⟨h3, (firstMoves_eq_of_le (Nat.le_add_right n n)
          (h3.trans (firstMoves_wordExt x).symm)).trans hx, h4⟩
    · have : ({w | firstMoves (n + n) w = x} ∩ ({w | firstMoves n w = u} ∩ shift^[n + j] ⁻¹' F) :
          Set (ℕ → Bool)) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun w ⟨h3, h4, _⟩ => hx ?_
        have h3 : firstMoves (n + n) w = x := h3
        exact (firstMoves_eq_of_le (Nat.le_add_right n n)
          (h3.trans (firstMoves_wordExt x).symm)).symm.trans h4
      rw [this]; simp
  have hone : ∀ u, prefixLaw μ n u = ∑ x : Fin (n + n) → Bool,
      if firstMoves n (wordExt x) = u then prefixLaw μ (n + n) x else 0 := by
    intro u
    have h1 := integral_firstMoves (μ := μ) (n := n + n)
      fun x => if firstMoves n (wordExt x) = u then 1 else 0
    have h2 := integral_firstMoves (μ := μ) (n := n) fun x => if x = u then 1 else 0
    have h3 : (fun w => if firstMoves n (wordExt (firstMoves (n + n) w)) = u then (1 : ℝ) else 0) =
        fun w => if firstMoves n w = u then 1 else 0 := by
      funext w
      rw [firstMoves_eq_of_le (Nat.le_add_right n n) (firstMoves_wordExt (firstMoves (n + n) w))]
    rw [h3, h2] at h1
    simpa using h1
  obtain ⟨x₀, hx₀⟩ := Finite.exists_min (prefixLaw μ (n + n))
  set δ := prefixLaw μ (n + n) x₀ with hδ
  have hδ0 : 0 < δ := by
    have := hposall n (wordExt x₀); rwa [cylMass_wordExt] at this
  have hδ1 : δ ≤ 1 := prefixLaw_le_one _ _
  -- the contraction, in the form of a lower bound for an arbitrary function
  have hlow : ∀ (φ : (Fin n → Bool) → ℝ) (m : ℝ), (∀ v, m ≤ φ v) → ∀ u v,
      m * prefixLaw μ n u + δ * (φ v - m) ≤ ∑ x : Fin (n + n) → Bool,
        if firstMoves n (wordExt x) = u then
          prefixLaw μ (n + n) x * φ (firstMoves n (shift^[n] (wordExt x))) else 0 := by
    intro φ m hm u v
    let y : ℕ → Bool := fun i => if i < n then wordExt u i else wordExt v (i - n)
    have hag := fun i hi => eq_of_firstMoves_eq (firstMoves_wordExt (firstMoves (n + n) y)) (i := i) hi
    have hy1 : firstMoves n (wordExt (firstMoves (n + n) y)) = u := by
      rw [firstMoves_eq_of_agree (w' := y) fun i hi => hag i (by omega),
        firstMoves_eq_of_agree (w' := wordExt u) fun i hi => by simp [y, hi], firstMoves_wordExt]
    have hy2 : firstMoves n (shift^[n] (wordExt (firstMoves (n + n) y))) = v := by
      rw [firstMoves_shift_iterate_congr hag le_rfl]
      rw [firstMoves_eq_of_agree (w' := wordExt v) fun i hi => by rw [shift_iterate]; simp [y],
        firstMoves_wordExt]
    have h1 : m * prefixLaw μ n u + δ * (φ v - m) ≤ m * prefixLaw μ n u +
        prefixLaw μ (n + n) (firstMoves (n + n) y) * (φ v - m) := by
      have := mul_le_mul_of_nonneg_right (hx₀ (firstMoves (n + n) y)) (sub_nonneg.2 (hm v))
      linarith
    refine h1.trans ?_
    rw [hone u, Finset.mul_sum, ← le_sub_iff_add_le', ← Finset.sum_sub_distrib]
    have h2 : ∀ x ∈ (Finset.univ : Finset (Fin (n + n) → Bool)), 0 ≤
        (if firstMoves n (wordExt x) = u then
          prefixLaw μ (n + n) x * φ (firstMoves n (shift^[n] (wordExt x))) else 0) -
        m * (if firstMoves n (wordExt x) = u then prefixLaw μ (n + n) x else 0) := by
      intro x _
      split_ifs
      · have := mul_nonneg (prefixLaw_nonneg μ (n + n) x)
          (sub_nonneg.2 (hm (firstMoves n (shift^[n] (wordExt x)))))
        linarith
      · simp
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum h2 (Finset.mem_univ (firstMoves (n + n) y)))
    rw [hy1, hy2]
    simp only [ite_true]
    ring
  have hosc : ∀ j e, 0 ≤ e → (∀ u v, f j u - f j v ≤ e) →
      ∀ u v, f (n + j) u - f (n + j) v ≤ (1 - δ) * e := by
    intro j e he h u v
    obtain ⟨v₁, hv₁⟩ := Finite.exists_min (f j)
    obtain ⟨v₂, hv₂⟩ := Finite.exists_max (f j)
    have h1 := hlow (f j) (f j v₁) hv₁ v v₂
    rw [← hsplit] at h1
    have h2 := hlow (fun x => -f j x) (-f j v₂) (fun x => neg_le_neg (hv₂ x)) u v₁
    have h3 : (∑ x : Fin (n + n) → Bool, if firstMoves n (wordExt x) = u then
        prefixLaw μ (n + n) x * -f j (firstMoves n (shift^[n] (wordExt x))) else 0) =
        -(prefixLaw μ n u * f (n + j) u) := by
      rw [hsplit, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    rw [h3] at h2
    have h4 := h v₂ v₁
    have hD : 0 ≤ f j v₂ - f j v₁ := sub_nonneg.2 (hv₁ v₂)
    have hpv : prefixLaw μ n v ≤ 1 := prefixLaw_le_one _ _
    have hpu : prefixLaw μ n u ≤ 1 := prefixLaw_le_one _ _
    have h5 : f j v₁ + δ * (f j v₂ - f j v₁) ≤ f (n + j) v := by
      refine le_of_mul_le_mul_left ?_ (hp v)
      nlinarith [mul_nonneg hδ0.le hD, hp v]
    have h6 : f (n + j) u ≤ f j v₂ - δ * (f j v₂ - f j v₁) := by
      refine le_of_mul_le_mul_left ?_ (hp u)
      nlinarith [mul_nonneg hδ0.le hD, hp u]
    have h7 : (1 - δ) * (f j v₂ - f j v₁) ≤ (1 - δ) * e :=
      mul_le_mul_of_nonneg_left h4 (by linarith)
    nlinarith [mul_nonneg hδ0.le hD]
  have hoscpow : ∀ i r u v, f (i * n + r) u - f (i * n + r) v ≤ (1 - δ) ^ i := by
    intro i
    induction i with
    | zero => intro r u v; rw [pow_zero]; linarith [hf0 (0 * n + r) v, hf1 (0 * n + r) u]
    | succ i ih =>
      intro r u v
      have := hosc (i * n + r) _ (pow_nonneg (by linarith) i) (ih r) u v
      rw [show (i + 1) * n + r = n + (i * n + r) by ring, pow_succ']
      exact this
  have hmean : ∀ j, μ.real F = ∑ u, prefixLaw μ n u * f j u := by
    intro j
    have h1 := measure_preimage_firstMoves_inter μ n Finset.univ (hmF j)
    simp only [Finset.coe_univ, Set.preimage_univ, Set.univ_inter] at h1
    rw [measureReal_def, ← (hs.iterate j).measure_preimage hF.nullMeasurableSet, h1,
      ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun u _ => hmul j u
  have hlim : ∀ u, Tendsto (fun j => f j u) atTop (𝓝 (μ.real F)) := by
    intro u
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one hε (show 1 - δ < 1 by linarith)
    refine ⟨i * n, fun j hj => lt_of_le_of_lt ?_ hi⟩
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hsum := sum_prefixLaw (μ := μ) n
    have h1 : f (i * n + r) u - μ.real F =
        ∑ v, prefixLaw μ n v * (f (i * n + r) u - f (i * n + r) v) := by
      simp only [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, ← hmean]
    rw [Real.dist_eq, h1, abs_le]
    constructor
    · calc -(1 - δ) ^ i = ∑ v : Fin n → Bool, prefixLaw μ n v * -(1 - δ) ^ i := by
            rw [← Finset.sum_mul, hsum, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
            (by linarith [hoscpow i r v u]) (hp v).le
    · calc _ ≤ ∑ v : Fin n → Bool, prefixLaw μ n v * (1 - δ) ^ i :=
            Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (hoscpow i r u v) (hp v).le
        _ = _ := by rw [← Finset.sum_mul, hsum, one_mul]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := (hlim (firstMoves n (shift^[m] (wordExt x)))).const_mul (prefixLaw μ (n + m) x)
  rw [← tendsto_add_atTop_iff_nat m]
  refine h.congr fun j => ?_
  have h1 := hmk m j (wordExt x)
  rw [cylMass_wordExt, firstMoves_wordExt, Nat.add_comm m j] at h1
  exact h1.symm

/-- A stationary Markov law of order at most `n` that gives positive mass to every word of length
`n + 1` is one of the restricted alternatives at horizon `n`. -/
theorem markov_mem_markovSources (hs : MeasurePreserving shift μ μ) (hM : IsMarkovOfOrder n μ)
    (hpos : ∀ x : Fin (n + 1) → Bool, 0 < prefixLaw μ (n + 1) x) :
    μ ∈ markovSources (firstMean (prefixLaw μ (n + 1))) (nextEntropy (prefixLaw μ (n + 1))) n := by
  have hm := isMixing_of_markov_pos hs hM hpos
  exact ⟨⟨inferInstance, ergodic_of_isMixing hs hm, (firstMean_prefixLaw n).symm,
    tendsto_wordEntropy_markov hs hM⟩, hm, hM, hpos⟩

end

end OnePriceHistoryVersusEveryRisk
