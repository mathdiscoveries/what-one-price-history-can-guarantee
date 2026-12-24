/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Defs
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Independence.InfinitePi

/-!
# The independent source

The product measure on infinite histories with down probability `q` is stationary, mixing and
ergodic. Its prefix laws are the products `B_{n,q}`, its entropy rate is `h(q)`, and for `0 < q < 1`
it lies in every restricted class `markovSources q (h q) n`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

noncomputable section

/-- The law of one move with down probability `q`. -/
def coin (q : ℝ) : Measure Bool :=
  ENNReal.ofReal q • Measure.dirac true + ENNReal.ofReal (1 - q) • Measure.dirac false

/-- The source of independent moves with down probability `q`. -/
def iidSource (q : ℝ) : Measure (ℕ → Bool) := Measure.infinitePi fun _ => coin q

/-- The mass that `coin q` gives to a move. -/
def coinMass (q : ℝ) (b : Bool) : ℝ := if b = true then q else 1 - q

lemma isProbabilityMeasure_coin {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsProbabilityMeasure (coin q) := by
  constructor
  simp only [coin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
    smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_add h0 (by linarith)]
  simp

lemma coin_singleton {q : ℝ} (b : Bool) : coin q {b} = ENNReal.ofReal (coinMass q b) := by
  cases b <;> simp [coin, coinMass]

lemma coinMass_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b : Bool) : 0 ≤ coinMass q b := by
  unfold coinMass; split_ifs <;> linarith

lemma coinMass_pos {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (b : Bool) : 0 < coinMass q b := by
  unfold coinMass; split_ifs <;> linarith

lemma isProbabilityMeasure_iidSource {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    IsProbabilityMeasure (iidSource q) := by
  have := isProbabilityMeasure_coin h0 h1
  unfold iidSource; infer_instance

lemma downCount_le {n : ℕ} (x : Fin n → Bool) : downCount x ≤ n := by
  simpa [downCount] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) fun i => x i = true

lemma iidMass_eq_prod (q : ℝ) {n : ℕ} (x : Fin n → Bool) :
    iidMass q x = ∏ i, coinMass q (x i) := by
  have hc : (Finset.univ.filter fun i => ¬ x i = true).card = n - downCount x := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => x i = true)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    unfold downCount; omega
  simp only [coinMass, Finset.prod_ite, Finset.prod_const, hc]
  rfl

lemma measurable_firstMoves (n : ℕ) : Measurable (firstMoves n) := by
  unfold firstMoves; fun_prop

lemma measurableSet_firstMoves_eq (n : ℕ) (x : Fin n → Bool) :
    MeasurableSet {w | firstMoves n w = x} :=
  measurable_firstMoves n (measurableSet_singleton x)

lemma prefixLaw_iidSource {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (n : ℕ) (x : Fin n → Bool) :
    prefixLaw (iidSource q) n x = iidMass q x := by
  have := isProbabilityMeasure_coin h0 h1
  let e : ℕ → Bool := fun i => if h : i < n then x ⟨i, h⟩ else false
  have hs : {w : ℕ → Bool | firstMoves n w = x} =
      Set.pi (Finset.range n : Finset ℕ) fun i => {e i} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, Set.mem_singleton_iff]
    constructor
    · rintro rfl i hi
      simp [e, hi, firstMoves]
    · intro h
      funext i
      simpa [e, firstMoves] using h i i.2
  rw [prefixLaw, hs, measureReal_def, iidSource,
    Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [coin_singleton]
  rw [ENNReal.toReal_prod, Finset.prod_range, iidMass_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_ofReal (coinMass_nonneg h0 h1 _)]
  simp [e]

lemma iidMass_cons (q : ℝ) {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    iidMass q (Fin.cons b x : Fin (n + 1) → Bool) = coinMass q b * iidMass q x := by
  simp [iidMass_eq_prod, Fin.prod_univ_succ]

lemma sum_words_succ {n : ℕ} (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x = ∑ b : Bool, ∑ x : Fin n → Bool, f (Fin.cons b x) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => Bool) _ _ fun _ => rfl).symm

lemma sum_iidMass (q : ℝ) (n : ℕ) : ∑ x : Fin n → Bool, iidMass q x = 1 := by
  induction n with
  | zero => simp [iidMass_eq_prod]
  | succ n ih =>
    rw [sum_words_succ]
    simp [iidMass_cons, ← Finset.mul_sum, ih, coinMass]

lemma wordEntropy_iidMass (q : ℝ) (n : ℕ) :
    wordEntropy (fun x : Fin n → Bool => iidMass q x) = n * Real.binEntropy q := by
  unfold wordEntropy
  induction n with
  | zero => simp [iidMass_eq_prod]
  | succ n ih =>
    rw [sum_words_succ]
    simp only [iidMass_cons, Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ih, sum_iidMass]
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [coinMass]
    ring

lemma shift_iterate (j : ℕ) (w : ℕ → Bool) (i : ℕ) : shift^[j] w i = w (i + j) := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; simp [shift, Nat.add_assoc]

lemma measurable_shift : Measurable shift := by unfold shift; fun_prop

lemma measurePreserving_shift_iidSource {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    MeasurePreserving shift (iidSource q) (iidSource q) := by
  have := isProbabilityMeasure_coin h0 h1
  refine ⟨measurable_shift, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hpre : shift ⁻¹' (Set.pi s t) =
      Set.pi (s.map ⟨(· + 1), add_left_injective 1⟩ : Finset ℕ) fun i => t (i - 1) := by
    ext w; simp [shift, Set.mem_pi]
  rw [Measure.map_apply measurable_shift (.pi s.countable_toSet fun i hi => ht i), hpre, iidSource,
    Measure.infinitePi_pi _ (fun i _ => ht _)]
  simp

lemma isMixing_iidSource {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : IsMixing (iidSource q) := by
  have := isProbabilityMeasure_coin h0 h1
  have := isProbabilityMeasure_iidSource h0 h1
  intro E F hE hF
  have hindep : iIndep (fun i : ℕ => MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤)
      (iidSource q) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => coin q) (X := fun _ b => b) fun _ => measurable_id
  have hle : ∀ i : ℕ, MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤ ≤ MeasurableSpace.pi :=
    fun i => (measurable_pi_apply i).comap_le
  have hinv : ∀ j, (iidSource q).real (shift^[j] ⁻¹' F) = (iidSource q).real F := fun j => by
    rw [measureReal_def, ((measurePreserving_shift_iidSource h0 h1).iterate j).measure_preimage
      hF.nullMeasurableSet, measureReal_def]
  induction E, hE using MeasurableSpace.induction_on_inter
    (generateFrom_measurableCylinders (α := fun _ : ℕ => Bool)).symm
    isPiSystem_measurableCylinders with
  | empty => simp
  | basic E hE =>
    obtain ⟨s, S, hS, rfl⟩ := (mem_measurableCylinders _).1 hE
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (s.sup id)] with j hj
    have hdisj : Disjoint (s : Set ℕ) (Set.Ici j) := by
      rw [Set.disjoint_left]
      intro i hi hij
      have : i ≤ s.sup id := Finset.le_sup (f := id) hi
      simp only [Set.mem_Ici] at hij; omega
    have hI := indep_iSup_of_disjoint hle hindep hdisj
    have h1' : MeasurableSet[⨆ i ∈ (s : Set ℕ),
        MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤] (cylinder s S) := by
      have : Measurable[⨆ i ∈ (s : Set ℕ), MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤]
          (s.restrict : (ℕ → Bool) → (s → Bool)) := by
        refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
        exact Measurable.mono (comap_measurable _)
          (le_iSup₂_of_le (i : ℕ) i.2 le_rfl) le_rfl
      exact this hS
    have h2' : MeasurableSet[⨆ i ∈ Set.Ici j,
        MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤] (shift^[j] ⁻¹' F) := by
      have : Measurable[⨆ i ∈ Set.Ici j, MeasurableSpace.comap (fun w : ℕ → Bool => w i) ⊤]
          (shift^[j]) := by
        refine @Measurable.of_eval _ _ _ (_) _ _ fun i => ?_
        simp only [shift_iterate]
        exact Measurable.mono (comap_measurable _)
          (le_iSup₂_of_le (i + j) (by simp) le_rfl) le_rfl
      exact this hF
    have := (Indep_iff _ _ _).1 hI _ _ h1' h2'
    have hr := congrArg ENNReal.toReal this
    rw [ENNReal.toReal_mul] at hr
    rw [← hinv j]
    exact hr.symm
  | compl E hE ih =>
    have h : ∀ j, (iidSource q).real (Eᶜ ∩ shift^[j] ⁻¹' F) =
        (iidSource q).real F - (iidSource q).real (E ∩ shift^[j] ⁻¹' F) := fun j => by
      have := measureReal_inter_add_sdiff (μ := iidSource q) (s := shift^[j] ⁻¹' F) hE
      rw [hinv] at this
      rw [Set.inter_comm E, ← this]
      have h2 : Eᶜ ∩ shift^[j] ⁻¹' F = shift^[j] ⁻¹' F \ E := by ext; simp [and_comm]
      rw [h2]; ring
    simp only [h, probReal_compl_eq_one_sub hE]
    have := ih.const_sub ((iidSource q).real F)
    convert this using 2; ring
  | iUnion f hd hf ih =>
    have hs := (measure_iUnion hd hf (μ := iidSource q))
    have hsum : HasSum (fun i => (iidSource q).real (f i)) ((iidSource q).real (⋃ i, f i)) := by
      simp only [measureReal_def, hs]
      exact (ENNReal.summable_toReal (hs ▸ measure_ne_top _ _)).hasSum_iff.2
        (ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _).symm
    have hj : ∀ j, (iidSource q).real ((⋃ i, f i) ∩ shift^[j] ⁻¹' F) =
        ∑' i, (iidSource q).real (f i ∩ shift^[j] ⁻¹' F) := fun j => by
      rw [Set.iUnion_inter, measureReal_def, measure_iUnion
        (fun a b hab => (hd hab).mono Set.inter_subset_left Set.inter_subset_left)
        fun i => (hf i).inter ((measurable_shift.iterate j) hF),
        ENNReal.tsum_toReal_eq fun i => measure_ne_top _ _]
      rfl
    simp only [hj]
    rw [← hsum.tsum_eq, ← tsum_mul_right]
    refine tendsto_tsum_of_dominated_convergence hsum.summable ih (.of_forall fun j i => ?_)
    rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_mono Set.inter_subset_left

/-- A mixing shift-invariant probability law is ergodic. -/
lemma ergodic_of_isMixing {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ]
    (hp : MeasurePreserving shift μ μ) (hm : IsMixing μ) : Ergodic shift μ := by
  refine ⟨hp, ⟨fun s hs hinv => ?_⟩⟩
  obtain ⟨t, -, ht, hst⟩ := hs.exists_measurable_subset_ae_eq
  have hts : shift ⁻¹' t =ᵐ[μ] t :=
    (hp.quasiMeasurePreserving.preimage_ae_eq hst).trans (hinv.trans hst.symm)
  have hit : ∀ j, shift^[j] ⁻¹' t =ᵐ[μ] t := fun j => by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [Function.iterate_succ, Set.preimage_comp]
      exact (hp.quasiMeasurePreserving.preimage_ae_eq ih).trans hts
  have hconst : ∀ j, μ.real (t ∩ shift^[j] ⁻¹' t) = μ.real t := fun j => by
    have h : (t ∩ shift^[j] ⁻¹' t : Set (ℕ → Bool)) =ᵐ[μ] t := by
      filter_upwards [(eventuallyEqSet_iff.1 (hit j))] with w hw
      exact propext ⟨fun h => h.1, fun h => ⟨h, hw.2 h⟩⟩
    exact measureReal_congr h
  have hlim := hm t t ht ht
  simp only [hconst] at hlim
  have h := tendsto_nhds_unique hlim tendsto_const_nhds
  have h01 : μ.real t = 0 ∨ μ.real t = 1 := by
    have : μ.real t * (μ.real t - 1) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact .inl h
    · exact .inr (by linarith)
  rw [eventuallyEmptyOrUniv_iff]
  rcases h01 with h | h
  · refine .inr ?_
    have h0 : μ t = 0 := by simpa [measureReal_def, ENNReal.toReal_eq_zero_iff] using h
    filter_upwards [eventuallyEqSet_iff.1 hst, measure_eq_zero_iff_ae_notMem.1 h0] with w hw hn
    exact fun hs => hn (hw.2 hs)
  · refine .inl ?_
    have h0 : ∀ᵐ w ∂μ, w ∈ t := by
      rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
      exact (mem_ae_iff_prob_eq_one ht).2 h
    filter_upwards [eventuallyEqSet_iff.1 hst, h0] with w hw hn
    exact hw.1 hn

lemma prod_firstMoves (f : Bool → ℝ) (n : ℕ) (w : ℕ → Bool) :
    ∏ i, f (firstMoves n w i) = ∏ i ∈ Finset.range n, f (w i) := by
  simp [firstMoves, Finset.prod_range]

lemma isMarkovOfOrder_iidSource {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) :
    IsMarkovOfOrder k (iidSource q) := by
  intro m w
  simp only [prefixLaw_iidSource h0 h1, iidMass_eq_prod, prod_firstMoves, Finset.prod_range_succ,
    shift_iterate]
  ring

/-- The independent source belongs to `𝒜(q, h(q))`. -/
theorem iidSource_mem_sources {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    iidSource q ∈ sources q (Real.binEntropy q) := by
  have := isProbabilityMeasure_iidSource h0 h1
  refine ⟨inferInstance, ergodic_of_isMixing (measurePreserving_shift_iidSource h0 h1)
    (isMixing_iidSource h0 h1), ?_, ?_⟩
  · have := prefixLaw_iidSource h0 h1 1 fun _ => true
    simp only [prefixLaw, iidMass_eq_prod, coinMass] at this
    rw [show {w : ℕ → Bool | w 0 = true} = {w | firstMoves 1 w = fun _ => true} by
      ext w; simp [firstMoves, funext_iff], this]
    simp
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [show prefixLaw (iidSource q) n = fun x => iidMass q x from
      funext (prefixLaw_iidSource h0 h1 n), wordEntropy_iidMass]
    field_simp

/-- For `0 < q < 1` the independent source belongs to every restricted class at rate `h(q)`. -/
theorem iidSource_mem_markovSources {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (n : ℕ) :
    iidSource q ∈ markovSources q (Real.binEntropy q) n := by
  refine ⟨iidSource_mem_sources h0.le h1.le, isMixing_iidSource h0.le h1.le,
    isMarkovOfOrder_iidSource h0.le h1.le n, fun x => ?_⟩
  rw [prefixLaw_iidSource h0.le h1.le, iidMass_eq_prod]
  exact Finset.prod_pos fun i _ => coinMass_pos h0 h1 _

end

end OnePriceHistoryVersusEveryRisk
