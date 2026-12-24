/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Entropy
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Measures from consistent word laws

Finite measures on infinite histories are determined by their prefix laws, and every consistent family of word
laws comes from a probability measure.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The infinite history that starts with `x` and continues with up moves. -/
def wordExt {k : ℕ} (x : Fin k → Bool) : ℕ → Bool := fun i => if h : i < k then x ⟨i, h⟩ else false

lemma firstMoves_wordExt {k : ℕ} (x : Fin k → Bool) : firstMoves k (wordExt x) = x := by
  funext i; simp [firstMoves, wordExt]

lemma wordExt_snoc_of_lt {k : ℕ} (x : Fin k → Bool) (b : Bool) {i : ℕ} (hi : i < k) :
    wordExt (Fin.snoc x b : Fin (k + 1) → Bool) i = wordExt x i := by
  have h : i < k + 1 := by omega
  simp [wordExt, hi, h, Fin.snoc]

lemma wordExt_snoc_last {k : ℕ} (x : Fin k → Bool) (b : Bool) :
    wordExt (Fin.snoc x b : Fin (k + 1) → Bool) k = b := by
  simp [wordExt, Fin.snoc]

lemma firstMoves_eq_of_agree {k : ℕ} {w w' : ℕ → Bool} (h : ∀ i < k, w i = w' i) :
    firstMoves k w = firstMoves k w' := funext fun i => h i i.2

lemma eq_of_firstMoves_eq {k i : ℕ} {w w' : ℕ → Bool} (h : firstMoves k w = firstMoves k w')
    (hi : i < k) : w i = w' i := congrFun h ⟨i, hi⟩

lemma firstMoves_eq_of_le {j k : ℕ} (hjk : j ≤ k) {w w' : ℕ → Bool}
    (h : firstMoves k w = firstMoves k w') : firstMoves j w = firstMoves j w' :=
  firstMoves_eq_of_agree fun _ hi => eq_of_firstMoves_eq h (hi.trans_le hjk)

/-- The events that depend on a finite prefix of length at least `k₀`. -/
def prefixSets (k₀ : ℕ) : Set (Set (ℕ → Bool)) :=
  {s | ∃ k, k₀ ≤ k ∧ ∃ T : Set (Fin k → Bool), s = firstMoves k ⁻¹' T}

lemma generateFrom_prefixSets (k₀ : ℕ) :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) =
      MeasurableSpace.generateFrom (prefixSets k₀) := by
  refine le_antisymm ?_ ?_
  · rw [MeasurableSpace.pi_eq_generateFrom_projections]
    refine MeasurableSpace.generateFrom_mono ?_
    rintro _ ⟨i, A, -, rfl⟩
    refine ⟨max k₀ (i + 1), le_max_left _ _,
      {x | x ⟨i, (Nat.lt_succ_self i).trans_le (le_max_right _ _)⟩ ∈ A}, rfl⟩
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨k, -, T, rfl⟩
    exact measurable_firstMoves k T.toFinite.measurableSet

lemma isPiSystem_prefixSets (k₀ : ℕ) : IsPiSystem (prefixSets k₀) := by
  rintro _ ⟨k, hk, T, rfl⟩ _ ⟨l, hl, T', rfl⟩ -
  refine ⟨max k l, hk.trans (le_max_left _ _),
    {x | (fun i : Fin k => x (Fin.castLE (le_max_left k l) i)) ∈ T ∧
      (fun i : Fin l => x (Fin.castLE (le_max_right k l) i)) ∈ T'}, rfl⟩

/-- Splitting an event by the first `k` moves. -/
lemma measure_preimage_firstMoves_inter (ρ : Measure (ℕ → Bool)) (k : ℕ) (T : Finset (Fin k → Bool))
    {G : Set (ℕ → Bool)} (hG : MeasurableSet G) :
    ρ (firstMoves k ⁻¹' T ∩ G) = ∑ x ∈ T, ρ ({w | firstMoves k w = x} ∩ G) := by
  have e : (firstMoves k ⁻¹' T ∩ G : Set (ℕ → Bool)) =
      ⋃ x ∈ T, ({w | firstMoves k w = x} ∩ G) := by
    ext w; simp
  have hd : (T : Set (Fin k → Bool)).PairwiseDisjoint
      fun x => {w : ℕ → Bool | firstMoves k w = x} ∩ G := by
    intro x _ y _ hxy
    refine Set.disjoint_left.2 fun w hw hw' => ?_
    exact hxy ((show firstMoves k w = x from hw.1).symm.trans hw'.1)
  rw [e, measure_biUnion_finset hd fun x _ => (measurableSet_firstMoves_eq k x).inter hG]

/-- Two finite measures on infinite histories agree if they give the same mass to every prefix of
length at least `k₀`. -/
theorem measure_ext_firstMoves (k₀ : ℕ) {ρ₁ ρ₂ : Measure (ℕ → Bool)} [IsFiniteMeasure ρ₁]
    (h : ∀ k, k₀ ≤ k → ∀ x : Fin k → Bool, ρ₁ {w | firstMoves k w = x} = ρ₂ {w | firstMoves k w = x}) :
    ρ₁ = ρ₂ := by
  classical
  have hmap : ∀ k, k₀ ≤ k → ∀ T : Set (Fin k → Bool),
      ρ₁ (firstMoves k ⁻¹' T) = ρ₂ (firstMoves k ⁻¹' T) := by
    intro k hk T
    have h1 := measure_preimage_firstMoves_inter ρ₁ k T.toFinite.toFinset MeasurableSet.univ
    have h2 := measure_preimage_firstMoves_inter ρ₂ k T.toFinite.toFinset MeasurableSet.univ
    simp only [Set.Finite.coe_toFinset, Set.inter_univ] at h1 h2
    rw [h1, h2]
    exact Finset.sum_congr rfl fun x _ => h k hk x
  refine ext_of_generate_finite (prefixSets k₀) (generateFrom_prefixSets k₀)
    (isPiSystem_prefixSets k₀) ?_ ?_
  · rintro _ ⟨k, hk, T, rfl⟩
    exact hmap k hk T
  · simpa using hmap k₀ le_rfl Set.univ

/-- Mixing follows from the case where the first event fixes a prefix of length at least `k₀`. -/
theorem isMixing_of_prefix {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (hs : MeasurePreserving shift μ μ) (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∀ (x : Fin k → Bool) (F : Set (ℕ → Bool)), MeasurableSet F →
      Tendsto (fun j => μ.real ({w | firstMoves k w = x} ∩ shift^[j] ⁻¹' F)) atTop
        (𝓝 (prefixLaw μ k x * μ.real F))) : IsMixing μ := by
  classical
  intro E F hE hF
  have hmF : ∀ j, MeasurableSet (shift^[j] ⁻¹' F) := fun j => (measurable_shift.iterate j) hF
  have hinv : ∀ j, μ.real (shift^[j] ⁻¹' F) = μ.real F := fun j => by
    rw [measureReal_def, (hs.iterate j).measure_preimage hF.nullMeasurableSet, measureReal_def]
  induction E, hE using MeasurableSpace.induction_on_inter (generateFrom_prefixSets k₀)
    (isPiSystem_prefixSets k₀) with
  | empty => simp
  | basic E hE =>
    obtain ⟨k, hk, T, rfl⟩ := hE
    have hsplit : ∀ G : Set (ℕ → Bool), MeasurableSet G → μ.real (firstMoves k ⁻¹' T ∩ G) =
        ∑ x ∈ T.toFinite.toFinset, μ.real ({w | firstMoves k w = x} ∩ G) := by
      intro G hG
      have h1 := measure_preimage_firstMoves_inter μ k T.toFinite.toFinset hG
      rw [Set.Finite.coe_toFinset] at h1
      rw [measureReal_def, h1, ENNReal.toReal_sum fun _ _ => measure_ne_top _ _]
      rfl
    have h2 := hsplit Set.univ MeasurableSet.univ
    simp only [Set.inter_univ] at h2
    simp only [hsplit _ (hmF _), h2, Finset.sum_mul]
    exact tendsto_finsetSum _ fun x _ => h k hk x F hF
  | compl E hE ih =>
    have h : ∀ j, μ.real (Eᶜ ∩ shift^[j] ⁻¹' F) = μ.real F - μ.real (E ∩ shift^[j] ⁻¹' F) := by
      intro j
      have := measureReal_inter_add_sdiff (μ := μ) (s := shift^[j] ⁻¹' F) hE
      rw [hinv] at this
      rw [Set.inter_comm E, ← this]
      have h2 : Eᶜ ∩ shift^[j] ⁻¹' F = shift^[j] ⁻¹' F \ E := by ext; simp [and_comm]
      rw [h2]; ring
    simp only [h, probReal_compl_eq_one_sub hE]
    have := ih.const_sub (μ.real F)
    convert this using 2; ring
  | iUnion f hd hf ih =>
    have hs := (measure_iUnion hd hf (μ := μ))
    have hsum : HasSum (fun i => μ.real (f i)) (μ.real (⋃ i, f i)) := by
      simp only [measureReal_def, hs]
      exact (ENNReal.summable_toReal (hs ▸ measure_ne_top _ _)).hasSum_iff.2
        (ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _).symm
    have hj : ∀ j, μ.real ((⋃ i, f i) ∩ shift^[j] ⁻¹' F) =
        ∑' i, μ.real (f i ∩ shift^[j] ⁻¹' F) := fun j => by
      rw [Set.iUnion_inter, measureReal_def, measure_iUnion
        (fun a b hab => (hd hab).mono Set.inter_subset_left Set.inter_subset_left)
        fun i => (hf i).inter (hmF j), ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
      rfl
    simp only [hj]
    rw [← hsum.tsum_eq, ← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence hsum.summable ih (.of_forall fun j i => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono Set.inter_subset_left

/-- A family of nonnegative masses on the words of length `n`, `n + 1`, …, of total mass one and such
that the two extensions of each word share its mass, is the family of prefix laws of a probability
measure on infinite histories. -/
theorem exists_measure_of_consistent (n : ℕ) (G : ∀ m : ℕ, (Fin (n + m) → Bool) → ℝ)
    (h0 : ∀ m x, 0 ≤ G m x) (h1 : ∑ x, G 0 x = 1)
    (hc : ∀ m x, G (m + 1) (Fin.snoc x true) + G (m + 1) (Fin.snoc x false) = G m x) :
    ∃ μ : Measure (ℕ → Bool), IsProbabilityMeasure μ ∧ ∀ m x, prefixLaw μ (n + m) x = G m x := by
  classical
  have hsum : ∀ m, ∑ x, G m x = 1 := by
    intro m
    induction m with
    | zero => exact h1
    | succ m ih => rw [← ih]; exact (sum_words_snoc _).trans (Finset.sum_congr rfl fun x _ => hc m x)
  let ρ : ℕ → Measure (ℕ → Bool) := fun m => ∑ x, ENNReal.ofReal (G m x) • Measure.dirac (wordExt x)
  have hρ : ∀ m, IsProbabilityMeasure (ρ m) := fun m => ⟨by
    simp only [ρ, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_smul, Pi.smul_apply,
      measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => h0 m x, hsum, ENNReal.ofReal_one]⟩
  have hint : ∀ m (f : (ℕ → Bool) → ℝ), ∫ w, f w ∂(ρ m) = ∑ x, G m x * f (wordExt x) := by
    intro m f
    rw [integral_finsetSum_measure fun x _ =>
      (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (h0 m x), smul_eq_mul]
  have hstab : ∀ j r (F : (Fin (n + j) → Bool) → ℝ),
      ∑ x, G (j + r) x * F (firstMoves (n + j) (wordExt x)) = ∑ x, G j x * F x := by
    intro j r F
    induction r with
    | zero =>
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [show firstMoves (n + j) (wordExt x) = x from firstMoves_wordExt x]
      rfl
    | succ r ih =>
      rw [← ih]
      refine (sum_words_snoc _).trans (Finset.sum_congr rfl fun x _ => ?_)
      have e : ∀ b, firstMoves (n + j)
          (wordExt (Fin.snoc x b : Fin (n + (j + r) + 1) → Bool)) =
          firstMoves (n + j) (wordExt x) := by
        intro b
        exact firstMoves_eq_of_agree fun i hi =>
          wordExt_snoc_of_lt x b (show i < n + (j + r) by omega)
      have h3 := hc (j + r) x
      calc _ = (G (j + r + 1) (Fin.snoc x true) + G (j + r + 1) (Fin.snoc x false)) *
            F (firstMoves (n + j) (wordExt x)) := by
            rw [add_mul]
            exact congrArg₂ _ (by rw [← e true]; rfl) (by rw [← e false]; rfl)
        _ = _ := by rw [h3]
  let P : ℕ → ProbabilityMeasure (ℕ → Bool) := fun m => ⟨ρ m, hρ m⟩
  let 𝓤 : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨π, -, hπ⟩ := isCompact_univ.ultrafilter_le_nhds (Ultrafilter.map P 𝓤) (by simp)
  have hπ' : Tendsto P 𝓤 (𝓝 π) := hπ
  have hπp : IsProbabilityMeasure (π : Measure (ℕ → Bool)) := π.2
  refine ⟨π, hπp, fun j y => ?_⟩
  have hcont : Continuous fun w : ℕ → Bool => if firstMoves (n + j) w = y then (1 : ℝ) else 0 := by
    have h1 : Continuous (firstMoves (n + j)) := by unfold firstMoves; fun_prop
    exact (continuous_of_discreteTopology (f := fun x => if x = y then (1 : ℝ) else 0)).comp h1
  have ht := ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨_, hcont⟩ : C(ℕ → Bool, ℝ))).tendsto π).comp hπ'
  have hev : ∀ᶠ m in (𝓤 : Filter ℕ), G j y =
      ∫ w, (if firstMoves (n + j) w = y then (1 : ℝ) else 0) ∂(ρ m) := by
    refine Ultrafilter.of_le _ (Filter.eventually_atTop.2 ⟨j, fun m hm => ?_⟩)
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [hint, hstab j r fun x => if x = y then 1 else 0]
    simp
  have hl := tendsto_nhds_unique (tendsto_const_nhds.congr' hev) ht
  have h2 := integral_firstMoves (μ := (π : Measure (ℕ → Bool))) (n := n + j)
    fun x => if x = y then 1 else 0
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h2
  rw [← h2]
  exact hl.symm

/-- Shift invariance from the prefix laws. -/
lemma measurePreserving_shift_of_cons {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] (k₀ : ℕ)
    (h : ∀ k, k₀ ≤ k → ∀ x : Fin k → Bool,
      prefixLaw μ (k + 1) (Fin.cons true x) + prefixLaw μ (k + 1) (Fin.cons false x) =
        prefixLaw μ k x) : MeasurePreserving shift μ μ := by
  refine ⟨measurable_shift, ?_⟩
  refine measure_ext_firstMoves k₀ fun k hk x => ?_
  rw [Measure.map_apply measurable_shift (measurableSet_firstMoves_eq k x)]
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)]
  refine Eq.trans ?_ (h k hk x)
  have h1 := integral_firstMoves (μ := μ) (n := k + 1)
    fun y => if (Fin.tail y : Fin k → Bool) = x then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1
  rw [sum_tail_eq] at h1
  rw [← h1]
  have e : (fun w : ℕ → Bool => if (Fin.tail (firstMoves (k + 1) w) : Fin k → Bool) = x then (1 : ℝ)
      else 0) = (shift ⁻¹' {w | firstMoves k w = x}).indicator fun _ => 1 := by
    funext w
    simp only [Set.indicator, tail_firstMoves, Set.mem_preimage, Set.mem_ofPred_eq]
    congr
  rw [e, integral_indicator_const _ (measurable_shift (measurableSet_firstMoves_eq k x))]
  simp [Measure.real]

end

end OnePriceHistoryVersusEveryRisk
