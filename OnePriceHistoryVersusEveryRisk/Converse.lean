/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Birkhoff
public import OnePriceHistoryVersusEveryRisk.Entropy
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A lower bound for the surprise of the source itself

For a source in `𝒜(q,H)` the mass of the observed word is almost surely at most `e^{-n(H - ε)}` for all
large `n`. The word mass is compared with the product of the conditional probabilities of each move
given the whole future, and the ergodic theorem is applied to the logarithms, cut off at a level `M`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {q H : ℝ} {μ : Measure (ℕ → Bool)}

/-- The probability `A_n(w)` that the source gives to the first `n` moves of `w`. -/
def ownMass (μ : Measure (ℕ → Bool)) (n : ℕ) (w : ℕ → Bool) : ℝ := prefixLaw μ n (firstMoves n w)

/-- The conditional probability of the first move of `w` given the next `k` moves, for a stationary
law: `A_{k+1}(w)` divided by the mass `A_k` of the moves `1, …, k`. -/
def backMass (μ : Measure (ℕ → Bool)) (k : ℕ) (w : ℕ → Bool) : ℝ :=
  ownMass μ (k + 1) w / ownMass μ k (shift w)

lemma firstMoves_succ (k : ℕ) (w : ℕ → Bool) :
    firstMoves (k + 1) w = Fin.cons (w 0) (firstMoves k (shift w)) := by
  funext t
  refine Fin.cases ?_ (fun t => ?_) t <;> simp [firstMoves, shift]

lemma ownMass_nonneg (n : ℕ) (w : ℕ → Bool) : 0 ≤ ownMass μ n w := prefixLaw_nonneg μ n _

lemma backMass_nonneg (k : ℕ) (w : ℕ → Bool) : 0 ≤ backMass μ k w :=
  div_nonneg (ownMass_nonneg _ _) (ownMass_nonneg _ _)

lemma measurable_ownMass (μ : Measure (ℕ → Bool)) (n : ℕ) : Measurable (ownMass μ n) :=
  (measurable_of_finite (prefixLaw μ n)).comp (measurable_firstMoves n)

lemma measurable_backMass (μ : Measure (ℕ → Bool)) (k : ℕ) : Measurable (backMass μ k) :=
  (measurable_ownMass μ _).div ((measurable_ownMass μ k).comp measurable_shift)

lemma ae_ownMass_pos [IsProbabilityMeasure μ] (n : ℕ) : ∀ᵐ w ∂μ, 0 < ownMass μ n w := by
  have h : ∀ x : Fin n → Bool, prefixLaw μ n x = 0 → ∀ᵐ w ∂μ, firstMoves n w ≠ x := by
    intro x hx
    rw [prefixLaw, measureReal_eq_zero_iff] at hx
    exact measure_eq_zero_iff_ae_notMem.1 hx
  have h2 : ∀ᵐ w ∂μ, ∀ x : Fin n → Bool, prefixLaw μ n x = 0 → firstMoves n w ≠ x :=
    ae_all_iff.2 fun x => by
      by_cases hx : prefixLaw μ n x = 0
      · filter_upwards [h x hx] with w hw _ using hw
      · exact Eventually.of_forall fun w h' => absurd h' hx
  filter_upwards [h2] with w hw
  exact (ownMass_nonneg n w).lt_of_ne fun h' => hw _ h'.symm rfl

lemma ae_shift_iterate (hs : MeasurePreserving shift μ μ) {p : (ℕ → Bool) → Prop}
    (h : ∀ᵐ w ∂μ, p w) : ∀ᵐ w ∂μ, ∀ i : ℕ, p (shift^[i] w) :=
  ae_all_iff.2 fun i => (hs.iterate i).quasiMeasurePreserving.ae h

lemma sum_cons_prefixLaw [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (k : ℕ)
    (x : Fin k → Bool) :
    ∑ b : Bool, prefixLaw μ (k + 1) (Fin.cons b x) = prefixLaw μ k x := by
  rw [← sum_tail_prefixLaw hs k x, sum_words_succ]
  exact Finset.sum_congr rfl fun b _ => by simp [Fin.tail_cons]

lemma prefixLaw_cons_le [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (k : ℕ)
    (b : Bool) (x : Fin k → Bool) : prefixLaw μ (k + 1) (Fin.cons b x) ≤ prefixLaw μ k x := by
  rw [← sum_cons_prefixLaw hs k x]
  exact Finset.single_le_sum (f := fun b => prefixLaw μ (k + 1) (Fin.cons b x))
    (fun b _ => prefixLaw_nonneg μ _ _) (Finset.mem_univ b)

lemma backMass_le_one [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (k : ℕ)
    (w : ℕ → Bool) : backMass μ k w ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (ownMass_nonneg _ _)
  unfold ownMass
  rw [firstMoves_succ]
  exact prefixLaw_cons_le hs k _ _

/-! ### The conditional probability given the whole future -/

/-- The information in the moves `1, …, k`, the move `0` being left out. -/
def futureFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → Bool)) where
  seq k := MeasurableSpace.comap (fun w => firstMoves k (shift w)) inferInstance
  mono' := by
    intro i j hij
    rw [← measurable_iff_comap_le]
    have h : (fun w : ℕ → Bool => firstMoves i (shift w)) =
        (fun x : Fin j → Bool => fun t : Fin i => x ⟨t, t.2.trans_le hij⟩) ∘
          fun w => firstMoves j (shift w) := by
      funext w t; rfl
    rw [h]
    exact (measurable_of_finite _).comp (comap_measurable _)
  le' k := ((measurable_firstMoves k).comp measurable_shift).comap_le

/-- The conditional probability of the move `b` at time `0` given the moves `1, …, k`. -/
lemma condExp_first [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) (b : Bool) (k : ℕ) :
    (fun w => prefixLaw μ (k + 1) (Fin.cons b (firstMoves k (shift w))) / ownMass μ k (shift w))
      =ᵐ[μ] μ[({w | w 0 = b} : Set (ℕ → Bool)).indicator fun _ => (1 : ℝ) | futureFiltration k] := by
  have hb : MeasurableSet {w : ℕ → Bool | w 0 = b} := by
    have h : Measurable fun w : ℕ → Bool => w 0 := measurable_pi_apply 0
    exact h (measurableSet_singleton b)
  have hF : (fun w : ℕ → Bool => prefixLaw μ (k + 1) (Fin.cons b (firstMoves k (shift w))) /
      ownMass μ k (shift w)) = fun w => (fun x : Fin k → Bool =>
        prefixLaw μ (k + 1) (Fin.cons b x) / prefixLaw μ k x) (firstMoves k (shift w)) := rfl
  have hint : Integrable (fun w : ℕ → Bool => prefixLaw μ (k + 1)
      (Fin.cons b (firstMoves k (shift w))) / ownMass μ k (shift w)) μ := by
    refine Integrable.of_bound (C := 1) ?_ (Eventually.of_forall fun w => ?_)
    · rw [hF]
      exact ((measurable_of_finite fun x : Fin k → Bool =>
        prefixLaw μ (k + 1) (Fin.cons b x) / prefixLaw μ k x).comp
        ((measurable_firstMoves k).comp measurable_shift)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (prefixLaw_nonneg _ _ _) (ownMass_nonneg _ _))]
      exact div_le_one_of_le₀ (prefixLaw_cons_le hs k _ _) (ownMass_nonneg _ _)
  refine ae_eq_condExp_of_forall_setIntegral_eq (futureFiltration.le k)
    ((integrable_const _).indicator hb) (fun s _ _ => hint.integrableOn) ?_ ?_
  · rintro s ⟨B, -, rfl⟩ -
    have hBm : MeasurableSet ((fun w => firstMoves k (shift w)) ⁻¹' B : Set (ℕ → Bool)) :=
      ((measurable_firstMoves k).comp measurable_shift) (Set.toFinite B).measurableSet
    rw [← integral_indicator hBm, ← integral_indicator hBm]
    classical
    have e1 : ((fun w => firstMoves k (shift w)) ⁻¹' B : Set (ℕ → Bool)).indicator
        (fun w => prefixLaw μ (k + 1) (Fin.cons b (firstMoves k (shift w))) /
          ownMass μ k (shift w)) = fun w => (fun z : Fin (k + 1) → Bool =>
            if Fin.tail z ∈ B then prefixLaw μ (k + 1) (Fin.cons b (Fin.tail z)) /
              prefixLaw μ k (Fin.tail z) else 0) (firstMoves (k + 1) w) := by
      funext w
      simp only [firstMoves_succ, Fin.tail_cons, Set.indicator, Set.mem_preimage, ownMass]
    have e2 : ((fun w => firstMoves k (shift w)) ⁻¹' B : Set (ℕ → Bool)).indicator
        (({w | w 0 = b} : Set (ℕ → Bool)).indicator fun _ => (1 : ℝ)) =
          fun w => (fun z : Fin (k + 1) → Bool =>
            if Fin.tail z ∈ B then (if z 0 = b then 1 else 0) else 0) (firstMoves (k + 1) w) := by
      funext w
      simp only [firstMoves_succ, Fin.tail_cons, Set.indicator, Set.mem_preimage, Fin.cons_zero,
        Set.mem_ofPred_eq]
    rw [e1, e2, integral_firstMoves, integral_firstMoves, sum_words_succ, sum_words_succ,
      Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset Bool))]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Fin.tail_cons, Fin.cons_zero]
    by_cases hx : x ∈ B
    · simp only [hx, ite_true]
      rw [← Finset.sum_mul, sum_cons_prefixLaw hs]
      have h0 : prefixLaw μ k x = 0 → prefixLaw μ (k + 1) (Fin.cons b x) = 0 := fun h =>
        le_antisymm (h ▸ prefixLaw_cons_le hs k b x) (prefixLaw_nonneg _ _ _)
      rw [mul_div_cancel_of_imp' h0]
      simp
    · simp [hx]
  · refine StronglyMeasurable.aestronglyMeasurable ?_
    rw [hF]
    refine Measurable.stronglyMeasurable ?_
    exact (measurable_of_finite fun x : Fin k → Bool =>
      prefixLaw μ (k + 1) (Fin.cons b x) / prefixLaw μ k x).comp (comap_measurable _)

/-- The conditional probability of the first move of `w` given all later moves, defined as the upper
limit of the conditional probabilities given the next `k` moves. For a stationary probability law it
is almost surely their limit, by `ae_tendsto_backMass`. -/
def futureMass (μ : Measure (ℕ → Bool)) (w : ℕ → Bool) : ℝ :=
  limsup (fun k => backMass μ k w) atTop

lemma measurable_futureMass (μ : Measure (ℕ → Bool)) : Measurable (futureMass μ) :=
  Measurable.limsup fun k => measurable_backMass μ k

/-- The conditional probabilities given finitely many later moves converge almost surely. -/
lemma ae_tendsto_backMass [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∀ᵐ w ∂μ, Tendsto (fun k => backMass μ k w) atTop (𝓝 (futureMass μ w)) := by
  have h1 : ∀ b : Bool, ∀ᵐ w ∂μ, ∃ l : ℝ, Tendsto (fun k => prefixLaw μ (k + 1)
      (Fin.cons b (firstMoves k (shift w))) / ownMass μ k (shift w)) atTop (𝓝 l) := by
    intro b
    filter_upwards [tendsto_ae_condExp (μ := μ) (ℱ := futureFiltration)
      (({w | w 0 = b} : Set (ℕ → Bool)).indicator fun _ => (1 : ℝ)),
      ae_all_iff.2 (condExp_first hs b)] with w h2 h3
    exact ⟨_, h2.congr fun k => (h3 k).symm⟩
  filter_upwards [ae_all_iff.2 h1] with w hw
  obtain ⟨l, hl⟩ := hw (w 0)
  have h2 : Tendsto (fun k => backMass μ k w) atTop (𝓝 l) := by
    refine hl.congr fun k => ?_
    unfold backMass
    conv_rhs => rw [ownMass, firstMoves_succ]
  rw [futureMass, h2.limsup_eq]
  exact h2

/-! ### The mass of a word against its mass given the future -/

lemma ownMass_telescope (k n : ℕ) (w : ℕ → Bool)
    (h : ∀ i m : ℕ, 0 < ownMass μ m (shift^[i] w)) :
    ownMass μ (n + k) w = ownMass μ k (shift^[n] w) *
      ∏ i ∈ Finset.range n, backMass μ (n - 1 - i + k) (shift^[i] w) := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have h1 := ih (shift w) fun i m => by
      rw [← Function.iterate_succ_apply]; exact h (i + 1) m
    have h2 : ownMass μ (n + 1 + k) w = backMass μ (n + k) w * ownMass μ (n + k) (shift w) := by
      unfold backMass
      rw [div_mul_cancel₀ _ (show ownMass μ (n + k) (shift w) ≠ 0 from (h 1 (n + k)).ne'),
        show n + 1 + k = n + k + 1 by omega]
    rw [h2, h1, Finset.prod_range_succ']
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]
    have h3 : ∀ i, n + 1 - 1 - (i + 1) + k = n - 1 - i + k := fun i => by omega
    simp only [h3, show n + 1 - 1 - 0 + k = n + k by omega]
    ring

lemma sum_append {n k : ℕ} (f : (Fin n → Bool) → ℝ) (g : (Fin k → Bool) → ℝ) :
    ∑ z : Fin (n + k) → Bool, f (fun i => z (Fin.castAdd k i)) * g (fun i => z (Fin.natAdd n i)) =
      (∑ x, f x) * ∑ y, g y := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  let e : (Fin (n + k) → Bool) ≃ (Fin n → Bool) × (Fin k → Bool) :=
    { toFun := fun z => (fun i => z (Fin.castAdd k i), fun i => z (Fin.natAdd n i))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun z => by
        funext t
        refine Fin.addCases (fun i => ?_) (fun i => ?_) t <;> simp
      right_inv := fun p => by ext <;> simp }
  exact Fintype.sum_equiv e _ _ fun z => rfl

/-- The first step in comparing `A_n` with conditional masses given the future. For a stationary law the
integrand is almost surely `A_n` divided by the conditional mass of the first `n` moves given the next
`k` moves. The bound itself does not need stationarity. -/
lemma integral_ownMass_ratio_le [IsProbabilityMeasure μ] (n k : ℕ) :
    ∫ w, ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w ∂μ ≤ 1 := by
  obtain ⟨F, hF⟩ : ∃ F : (Fin (n + k) → Bool) → ℝ, F = fun z =>
      prefixLaw μ n (fun i => z (Fin.castAdd k i)) *
        prefixLaw μ k (fun i => z (Fin.natAdd n i)) / prefixLaw μ (n + k) z := ⟨_, rfl⟩
  have h : ∀ w : ℕ → Bool, ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w =
      F (firstMoves (n + k) w) := by
    intro w
    rw [hF]
    have e : firstMoves k (shift^[n] w) = fun i => firstMoves (n + k) w (Fin.natAdd n i) := by
      funext i; simp [firstMoves, shift_iterate, Nat.add_comm]
    simp only [ownMass, e]
    rfl
  simp_rw [h]
  rw [integral_firstMoves, hF]
  calc _ ≤ ∑ z : Fin (n + k) → Bool, prefixLaw μ n (fun i => z (Fin.castAdd k i)) *
        prefixLaw μ k (fun i => z (Fin.natAdd n i)) := by
        refine Finset.sum_le_sum fun z _ => ?_
        have h0 : 0 ≤ prefixLaw μ n (fun i => z (Fin.castAdd k i)) *
          prefixLaw μ k (fun i => z (Fin.natAdd n i)) :=
          mul_nonneg (prefixLaw_nonneg _ _ _) (prefixLaw_nonneg _ _ _)
        rcases (prefixLaw_nonneg μ (n + k) z).eq_or_lt with hz | hz
        · rw [← hz, zero_mul]; exact h0
        · rw [mul_div_cancel₀ _ hz.ne']
    _ = 1 := by rw [sum_append, sum_prefixLaw, sum_prefixLaw, one_mul]

lemma integrable_firstMoves [IsProbabilityMeasure μ] {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    Integrable (fun w => f (firstMoves n w)) μ := by
  refine Integrable.of_bound (C := ∑ x, |f x|)
    ((measurable_of_finite f).comp (measurable_firstMoves n)).aestronglyMeasurable
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (f := fun x => |f x|) (fun x _ => abs_nonneg _) (Finset.mem_univ _)

/-- Fatou's lemma for the ratios of `integral_ownMass_ratio_le`. -/
lemma lintegral_liminf_ratio_le [IsProbabilityMeasure μ] (n : ℕ) :
    ∫⁻ w, liminf (fun k => ENNReal.ofReal
      (ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w)) atTop ∂μ ≤ 1 := by
  have hm : ∀ k, Measurable fun w =>
      ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w := fun k =>
    ((measurable_ownMass μ n).mul ((measurable_ownMass μ k).comp (measurable_shift.iterate n))).div
      (measurable_ownMass μ _)
  refine (lintegral_liminf_le fun k => (hm k).ennreal_ofReal).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.of_forall fun k => ?_).frequently
  have h0 : ∀ w, 0 ≤ ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w := fun w =>
    div_nonneg (mul_nonneg (ownMass_nonneg _ _) (ownMass_nonneg _ _)) (ownMass_nonneg _ _)
  have hi : Integrable (fun w =>
      ownMass μ n w * ownMass μ k (shift^[n] w) / ownMass μ (n + k) w) μ := by
    have := integrable_firstMoves (μ := μ) (n := n + k) fun z =>
      prefixLaw μ n (fun i => z (Fin.castAdd k i)) *
        prefixLaw μ k (fun i => z (Fin.natAdd n i)) / prefixLaw μ (n + k) z
    refine this.congr (Eventually.of_forall fun w => ?_)
    have e : firstMoves k (shift^[n] w) = fun i => firstMoves (n + k) w (Fin.natAdd n i) := by
      funext i; simp [firstMoves, shift_iterate, Nat.add_comm]
    simp only [ownMass, e]
    rfl
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall h0)]
  exact ENNReal.ofReal_le_one.2 (integral_ownMass_ratio_le n k)

lemma ae_ownMass_shift_pos [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∀ᵐ w ∂μ, ∀ i m : ℕ, 0 < ownMass μ m (shift^[i] w) :=
  ae_shift_iterate hs (ae_all_iff.2 fun m => ae_ownMass_pos m)

/-- The conditional probability of the first move given the whole future is almost surely positive. -/
lemma ae_futureMass_pos [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∀ᵐ w ∂μ, 0 < futureMass μ w := by
  have hfin := ae_lt_top' (f := fun w => liminf (fun k => ENNReal.ofReal
      (ownMass μ 1 w * ownMass μ k (shift^[1] w) / ownMass μ (1 + k) w)) atTop) (μ := μ) ?_
    ((lintegral_liminf_ratio_le 1).trans_lt ENNReal.one_lt_top).ne
  · filter_upwards [hfin, ae_ownMass_shift_pos hs, ae_tendsto_backMass hs] with w h1 h2 h3
    refine (ge_of_tendsto' h3 fun k => backMass_nonneg k w).lt_of_ne fun h0 => ?_
    rw [← h0] at h3
    have hpos : ∀ k, 0 < backMass μ k w := fun k => div_pos (h2 0 _) (h2 1 _)
    have h4 : Tendsto (fun k => (backMass μ k w)⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨h3, Eventually.of_forall hpos⟩)
    have h5 : Tendsto (fun k => ENNReal.ofReal
        (ownMass μ 1 w * ownMass μ k (shift^[1] w) / ownMass μ (1 + k) w)) atTop (𝓝 ⊤) := by
      refine ENNReal.tendsto_ofReal_nhds_top.2 ?_
      refine (h4.const_mul_atTop (h2 0 1)).congr fun k => ?_
      simp only [backMass, inv_div, Function.iterate_one, Function.iterate_zero, id,
        Nat.add_comm 1 k, mul_div_assoc]
    rw [h5.liminf_eq] at h1
    exact lt_irrefl _ h1
  · refine (Measurable.liminf fun k => Measurable.ennreal_ofReal ?_).aemeasurable
    exact ((measurable_ownMass μ 1).mul ((measurable_ownMass μ k).comp
      (measurable_shift.iterate 1))).div (measurable_ownMass μ _)

/-- Almost surely, for all large `n`, the mass of the first `n` moves is at most `(n + 1)²` times
the product of the conditional probabilities of each move given its whole future. -/
lemma ae_ownMass_le_prod [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∀ᵐ w ∂μ, ∀ᶠ n : ℕ in atTop, ownMass μ n w ≤
      ((n : ℝ) + 1) ^ 2 * ∏ i ∈ Finset.range n, futureMass μ (shift^[i] w) := by
  set W : ℕ → (ℕ → Bool) → ℝ := fun n w =>
    ownMass μ n w / ∏ i ∈ Finset.range n, futureMass μ (shift^[i] w) with hW
  have hWm : ∀ n, Measurable (W n) := fun n => (measurable_ownMass μ n).div
    (Finset.measurable_fun_prod _ fun i _ =>
      (measurable_futureMass μ).comp (measurable_shift.iterate i))
  have hint : ∀ n, ∫⁻ w, ENNReal.ofReal (W n w) ∂μ ≤ 1 := by
    intro n
    refine (le_of_eq (lintegral_congr_ae ?_)).trans (lintegral_liminf_ratio_le n)
    filter_upwards [ae_shift_iterate hs (ae_tendsto_backMass hs),
      ae_shift_iterate hs (ae_futureMass_pos hs), ae_ownMass_shift_pos hs] with w h1 h2 h3
    refine (Tendsto.liminf_eq ?_).symm
    refine ENNReal.tendsto_ofReal ?_
    have h4 : Tendsto (fun k => ∏ i ∈ Finset.range n, backMass μ (n - 1 - i + k) (shift^[i] w)) atTop
        (𝓝 (∏ i ∈ Finset.range n, futureMass μ (shift^[i] w))) := by
      refine tendsto_finsetProd _ fun i _ => (h1 i).comp ?_
      exact tendsto_atTop_mono (fun k => Nat.le_add_left k _) tendsto_id
    refine ((tendsto_const_nhds (x := ownMass μ n w)).div h4
      (Finset.prod_pos fun i _ => h2 i).ne').congr fun k => ?_
    simp only [Pi.div_apply]
    rw [ownMass_telescope k n w h3, mul_comm (ownMass μ k _), mul_div_mul_right _ _ (h3 n k).ne']
  have hbc : ∑' n : ℕ, μ {w | ((n : ℝ) + 1) ^ 2 ≤ W n w} ≠ ⊤ := by
    have hle : ∀ n : ℕ, μ {w | ((n : ℝ) + 1) ^ 2 ≤ W n w} ≤
        ENNReal.ofReal (1 / ((n : ℝ) + 1) ^ 2) := by
      intro n
      have hp : (0 : ℝ) < ((n : ℝ) + 1) ^ 2 := by positivity
      have h1 := meas_ge_le_lintegral_div (μ := μ) (hWm n).ennreal_ofReal.aemeasurable
        (ε := ENNReal.ofReal (((n : ℝ) + 1) ^ 2)) (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
      refine (measure_mono fun w hw => ?_).trans (h1.trans ?_)
      · exact ENNReal.ofReal_le_ofReal hw
      · rw [one_div, ENNReal.ofReal_inv_of_pos hp, ← one_div]
        exact ENNReal.div_le_div_right (hint n) _
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
    · exact ENNReal.ofReal_ne_top
    · have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using h
  filter_upwards [ae_eventually_notMem hbc, ae_shift_iterate hs (ae_futureMass_pos hs)] with w h1 h2
  filter_upwards [h1] with n hn
  have hp : 0 < ∏ i ∈ Finset.range n, futureMass μ (shift^[i] w) := Finset.prod_pos fun i _ => h2 i
  have h3 : W n w < ((n : ℝ) + 1) ^ 2 := not_le.1 hn
  rw [hW, div_lt_iff₀ hp] at h3
  exact h3.le

/-! ### The mean of the surprise given the future -/

/-- The surprise of the first move given `k` later moves, cut off at `M`, has mean at least
`H - 2 e^{-M}`. -/
lemma le_integral_min_backMass (hμ : μ ∈ sources q H) (M : ℕ) (k : ℕ) :
    H - 2 * Real.exp (-M) ≤ ∫ w, min (-Real.log (backMass μ k w)) M ∂μ := by
  have := hμ.1
  have hs := hμ.2.1.toMeasurePreserving
  obtain ⟨F, hF⟩ : ∃ F : (Fin (k + 1) → Bool) → ℝ, F = fun z =>
      min (-Real.log (prefixLaw μ (k + 1) z / prefixLaw μ k (Fin.tail z))) (M : ℝ) := ⟨_, rfl⟩
  have h : ∀ w : ℕ → Bool, min (-Real.log (backMass μ k w)) (M : ℝ) =
      F (firstMoves (k + 1) w) := by
    intro w
    rw [hF]
    simp only [backMass, ownMass]
    rw [firstMoves_succ, Fin.tail_cons]
  simp_rw [h]
  rw [integral_firstMoves, hF]
  have key : ∀ z : Fin (k + 1) → Bool, Real.negMulLog (prefixLaw μ (k + 1) z) +
      prefixLaw μ (k + 1) z * Real.log (prefixLaw μ k (Fin.tail z)) -
        Real.exp (-M) * prefixLaw μ k (Fin.tail z) ≤
      prefixLaw μ (k + 1) z * min (-Real.log (prefixLaw μ (k + 1) z /
        prefixLaw μ k (Fin.tail z))) (M : ℝ) := by
    intro z
    have hle : prefixLaw μ (k + 1) z ≤ prefixLaw μ k (Fin.tail z) := by
      conv_lhs => rw [← Fin.cons_self_tail z]
      exact prefixLaw_cons_le hs k _ _
    rcases (prefixLaw_nonneg μ (k + 1) z).eq_or_lt with hz | hz
    · rw [← hz]
      simp only [Real.negMulLog_zero, zero_mul, add_zero, zero_sub, neg_nonpos]
      exact mul_nonneg (Real.exp_pos _).le (prefixLaw_nonneg _ _ _)
    · set a := prefixLaw μ (k + 1) z
      set b := prefixLaw μ k (Fin.tail z)
      have hb : 0 < b := hz.trans_le hle
      have e1 : Real.negMulLog a + a * Real.log b = a * (-Real.log (a / b)) := by
        rw [Real.log_div hz.ne' hb.ne', Real.negMulLog]; ring
      rw [e1]
      rcases le_total (-Real.log (a / b)) (M : ℝ) with hM | hM
      · rw [min_eq_left hM]
        have : 0 ≤ Real.exp (-M) * b := by positivity
        linarith
      · rw [min_eq_right hM]
        have h1 : -Real.log (a / b) - M ≤ Real.exp (-M) * (b / a) := by
          have h2 : Real.log (Real.exp (-M) * (b / a)) = -Real.log (a / b) - M := by
            rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp,
              Real.log_div hb.ne' hz.ne', Real.log_div hz.ne' hb.ne']
            ring
          rw [← h2]
          have := Real.log_le_sub_one_of_pos (show 0 < Real.exp (-M) * (b / a) by positivity)
          linarith
        have h3 := mul_le_mul_of_nonneg_left h1 hz.le
        have h4 : a * (Real.exp (-M) * (b / a)) = Real.exp (-M) * b := by field_simp
        rw [h4] at h3
        linarith
  refine (sub_le_sub_right (le_nextEntropy hμ k) (2 * Real.exp (-M))).trans ?_
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun z _ => key z)
  · have e1 : ∑ z : Fin (k + 1) → Bool, prefixLaw μ (k + 1) z *
        Real.log (prefixLaw μ k (Fin.tail z)) = -wordEntropy (prefixLaw μ k) := by
      rw [sum_words_succ, Finset.sum_comm, wordEntropy, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [Fin.tail_cons]
      rw [← Finset.sum_mul, sum_cons_prefixLaw hs, Real.negMulLog]
      ring
    have e2 : ∑ z : Fin (k + 1) → Bool, prefixLaw μ k (Fin.tail z) = 2 := by
      rw [sum_words_succ]
      simp [Fin.tail_cons, sum_prefixLaw]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, e1, ← Finset.mul_sum, e2,
      nextEntropy_prefixLaw]
    unfold wordEntropy
    ring

lemma measurable_cut (μ : Measure (ℕ → Bool)) (M : ℕ) :
    Measurable fun w => min (-Real.log (futureMass μ w)) (M : ℝ) :=
  (Real.measurable_log.comp (measurable_futureMass μ)).neg.min measurable_const

lemma futureMass_mem [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ) :
    ∀ᵐ w ∂μ, 0 < futureMass μ w ∧ futureMass μ w ≤ 1 := by
  filter_upwards [ae_futureMass_pos hs, ae_tendsto_backMass hs] with w h1 h2
  exact ⟨h1, le_of_tendsto' h2 fun k => backMass_le_one hs k w⟩

lemma abs_cut_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (M : ℕ) :
    |min (-Real.log p) (M : ℝ)| ≤ M := by
  rw [abs_of_nonneg (le_min (neg_nonneg.2 (Real.log_nonpos h0 h1)) (Nat.cast_nonneg M))]
  exact min_le_right _ _

/-- The surprise of the first move given the whole future, cut off at `M`, has mean at least
`H - 2 e^{-M}`. -/
lemma le_integral_min_futureMass (hμ : μ ∈ sources q H) (M : ℕ) :
    H - 2 * Real.exp (-M) ≤ ∫ w, min (-Real.log (futureMass μ w)) (M : ℝ) ∂μ := by
  have := hμ.1
  have hs := hμ.2.1.toMeasurePreserving
  have hlim : Tendsto (fun k => ∫ w, min (-Real.log (backMass μ k w)) (M : ℝ) ∂μ) atTop
      (𝓝 (∫ w, min (-Real.log (futureMass μ w)) (M : ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (M : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun w => ?_) ?_
    · exact ((Real.measurable_log.comp (measurable_backMass μ k)).neg.min
        measurable_const).aestronglyMeasurable
    · exact abs_cut_le (backMass_nonneg k w) (backMass_le_one hs k w) M
    · filter_upwards [ae_tendsto_backMass hs, ae_futureMass_pos hs] with w h1 h2
      exact (h1.log h2.ne').neg.min tendsto_const_nhds
  exact ge_of_tendsto' hlim fun k => le_integral_min_backMass hμ M k

/-- **The source's own surprise.** Almost surely the mass of the first `n` moves is eventually at
most `e^{-n(H - ε)}`, for every `ε > 0`. -/
theorem ae_ownMass_le_exp (hμ : μ ∈ sources q H) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ownMass μ n w ≤ Real.exp (-(n * (H - ε))) := by
  have := hμ.1
  have hs := hμ.2.1.toMeasurePreserving
  have hB : ∀ M : ℕ, ∀ᵐ w ∂μ, Tendsto (fun n : ℕ =>
      (∑ i ∈ Finset.range n, min (-Real.log (futureMass μ (shift^[i] w))) (M : ℝ)) / n) atTop
        (𝓝 (∫ w, min (-Real.log (futureMass μ w)) (M : ℝ) ∂μ)) := by
    intro M
    refine tendsto_average_of_ergodic hμ.2.1
      (f := fun w => min (-Real.log (futureMass μ w)) (M : ℝ)) ?_
    refine Integrable.of_bound (C := M) (measurable_cut μ M).aestronglyMeasurable ?_
    filter_upwards [futureMass_mem hs] with w hw
    exact abs_cut_le hw.1.le hw.2 M
  filter_upwards [ae_all_iff.2 hB, ae_ownMass_le_prod hs,
    ae_shift_iterate hs (ae_futureMass_pos hs)] with w h1 h2 h3 ε hε
  have hexp : Tendsto (fun M : ℕ => 2 * Real.exp (-(M : ℝ))) atTop (𝓝 (2 * 0)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul 2
  rw [mul_zero] at hexp
  obtain ⟨M, hM⟩ := (hexp.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))).exists
  have hlog : Tendsto (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 1) / n)) atTop (𝓝 (2 * 0)) := by
    refine Tendsto.const_mul 2 ?_
    have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun n => ?_) ?_
      (show Tendsto (fun n : ℕ => 2 * (Real.log ((n : ℝ) + 1) / ((n : ℝ) + 1))) atTop (𝓝 0) by
        simpa using h.const_mul 2)
    · exact div_nonneg (Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]))
        (Nat.cast_nonneg n)
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hl : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith)
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  rw [mul_zero] at hlog
  have hmean := le_integral_min_futureMass hμ M
  filter_upwards [h2, (h1 M).eventually (lt_mem_nhds (show H - ε / 2 <
      ∫ w, min (-Real.log (futureMass μ w)) (M : ℝ) ∂μ by linarith)),
    hlog.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 2 by positivity)),
    eventually_gt_atTop 0] with n a1 a2 a3 hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < ∏ i ∈ Finset.range n, futureMass μ (shift^[i] w) := Finset.prod_pos fun i _ => h3 i
  refine a1.trans ?_
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_mul (by positivity) hp.ne', Real.log_pow,
    Real.log_prod fun i _ => (h3 i).ne']
  have h4 : ∑ i ∈ Finset.range n, min (-Real.log (futureMass μ (shift^[i] w))) (M : ℝ) ≤
      -∑ i ∈ Finset.range n, Real.log (futureMass μ (shift^[i] w)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i _ => min_le_left _ _
  rw [lt_div_iff₀ hn'] at a2
  rw [← mul_div_assoc, div_lt_iff₀ hn'] at a3
  push_cast
  nlinarith


end

end OnePriceHistoryVersusEveryRisk
