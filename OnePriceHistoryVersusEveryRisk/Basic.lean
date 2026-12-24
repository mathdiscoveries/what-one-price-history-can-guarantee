/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Iid

/-!
# Prefix laws and down fractions

Elementary facts about the prefix laws of a measure on infinite histories, and about the observed
down fraction.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {μ : Measure (ℕ → Bool)} {n : ℕ}

lemma prefixLaw_nonneg (μ : Measure (ℕ → Bool)) (n : ℕ) (x : Fin n → Bool) :
    0 ≤ prefixLaw μ n x := measureReal_nonneg

lemma prefixLaw_le_one [IsProbabilityMeasure μ] (n : ℕ) (x : Fin n → Bool) :
    prefixLaw μ n x ≤ 1 := measureReal_le_one

/-- The integral of a function of the first `n` moves is a finite sum over words. -/
lemma integral_firstMoves [IsProbabilityMeasure μ] (f : (Fin n → Bool) → ℝ) :
    ∫ w, f (firstMoves n w) ∂μ = ∑ x, prefixLaw μ n x * f x := by
  have h : (fun w => f (firstMoves n w)) =
      fun w => ∑ x, ({w | firstMoves n w = x} : Set (ℕ → Bool)).indicator (fun _ => f x) w := by
    funext w
    rw [Finset.sum_eq_single (firstMoves n w)]
    · simp
    · intro x _ hx; simp [Set.indicator, Ne.symm hx]
    · simp
  rw [h, integral_finsetSum _ fun x _ =>
    (integrable_const _).indicator (measurableSet_firstMoves_eq n x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_indicator_const _ (measurableSet_firstMoves_eq n x), smul_eq_mul, prefixLaw]

lemma sum_prefixLaw [IsProbabilityMeasure μ] (n : ℕ) : ∑ x, prefixLaw μ n x = 1 := by
  simpa using (integral_firstMoves (μ := μ) (n := n) fun _ => 1).symm

lemma isWordLaw_prefixLaw [IsProbabilityMeasure μ] (n : ℕ) : IsWordLaw (prefixLaw μ n) :=
  ⟨prefixLaw_nonneg μ n, sum_prefixLaw n⟩

lemma iidMass_nonneg {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) (x : Fin n → Bool) : 0 ≤ iidMass u x :=
  mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

lemma iidMass_pos {u : ℝ} (h0 : 0 < u) (h1 : u < 1) (x : Fin n → Bool) : 0 < iidMass u x :=
  mul_pos (pow_pos h0 _) (pow_pos (by linarith) _)

lemma isWordLaw_iidMass {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    IsWordLaw (iidMass u : (Fin n → Bool) → ℝ) := ⟨iidMass_nonneg h0 h1, sum_iidMass u n⟩

lemma isProbabilityMeasure_of_mem {q H : ℝ} (h : μ ∈ sources q H) : IsProbabilityMeasure μ := h.1

lemma measurePreserving_of_mem {q H : ℝ} (h : μ ∈ sources q H) : MeasurePreserving shift μ μ :=
  h.2.1.toMeasurePreserving

lemma markovSources_subset (q H : ℝ) (n : ℕ) : markovSources q H n ⊆ sources q H := fun _ h => h.1

lemma measurable_downFraction (n : ℕ) : Measurable (downFraction n) :=
  (measurable_of_finite fun x : Fin n → Bool => (downCount x : ℝ) / n).comp (measurable_firstMoves n)

lemma downFraction_nonneg (n : ℕ) (w : ℕ → Bool) : 0 ≤ downFraction n w := by
  unfold downFraction; positivity

lemma downFraction_le_one (n : ℕ) (w : ℕ → Bool) : downFraction n w ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast downCount_le _) (by positivity)

/-- The down count as a sum of indicators. -/
lemma downCount_firstMoves (n : ℕ) (w : ℕ → Bool) :
    (downCount (firstMoves n w) : ℝ) = ∑ i ∈ Finset.range n, if w i = true then 1 else 0 := by
  rw [Finset.sum_range fun i => if w i = true then (1 : ℝ) else 0]
  simp only [downCount, firstMoves, Finset.sum_boole]
  congr!

lemma measurableSet_down (i : ℕ) : MeasurableSet {w : ℕ → Bool | w i = true} := by
  have h : Measurable fun w : ℕ → Bool => w i := measurable_pi_apply i
  exact h (measurableSet_singleton true)

lemma measureReal_down_shift (hs : MeasurePreserving shift μ μ) (i : ℕ) :
    μ.real {w | w i = true} = μ.real {w | w 0 = true} := by
  have h := (hs.iterate i).measureReal_preimage (s := {w | w 0 = true})
    (measurableSet_down 0).nullMeasurableSet
  rw [← h]
  congr 1
  ext w
  change w i = true ↔ shift^[i] w 0 = true
  rw [shift_iterate, Nat.zero_add]

/-- The observed down fraction of a stationary source has the down frequency as its mean. -/
lemma integral_downFraction [IsProbabilityMeasure μ] (hs : MeasurePreserving shift μ μ)
    (hn : 1 ≤ n) : ∫ w, downFraction n w ∂μ = μ.real {w | w 0 = true} := by
  have hm : ∀ i : ℕ, MeasurableSet {w : ℕ → Bool | w i = true} := measurableSet_down
  have h : ∀ w, downFraction n w =
      (∑ i ∈ Finset.range n, ({w | w i = true} : Set (ℕ → Bool)).indicator (fun _ => (1 : ℝ)) w) / n := by
    intro w
    rw [downFraction, downCount_firstMoves]
    simp [Set.indicator]
  simp_rw [h]
  rw [integral_div, integral_finsetSum _ fun i _ => (integrable_const _).indicator (hm i)]
  simp_rw [fun i => integral_indicator_const (μ := μ) (1 : ℝ) (hm i), smul_eq_mul, mul_one,
    measureReal_down_shift hs]
  have : (n : ℝ) ≠ 0 := by positivity
  simp [this]

end

end OnePriceHistoryVersusEveryRisk
