/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.HorizonLimit

/-!
# The longer efficiency horizon

The bound for prefix probabilities of exchangeable laws, and the likelihood price of the risk-averse
null at a longer horizon.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

theorem exchangeable_prefix_bound_proof (n m : ℕ) (hm : 1 ≤ m) (P : (Fin (n + m) → Bool) → ℝ)
    (hP : IsWordLaw P) (hex : IsExchangeable P) (x : Fin n → Bool) :
    prefixMarginal m P x ≤ √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) *
      iidMass ((downCount x : ℝ) / n) x :=
  LongHorizon.prefixMarginal_le_of_isExchangeable n m hm P hP hex x

theorem longer_horizon_likelihood_proof (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ (n m : ℕ) (x : Fin n → Bool), (n : ℝ) * d ≤ downCount x →
      supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x ≤ 2) ∧
    (∀ n m : ℕ, 1 ≤ m → likelihoodPrice d (longNull d n m) ≤
      max 2 √(Real.pi * ((n : ℝ) + m) / (Real.exp 1 * m))) ∧
    ∀ n m : ℕ → ℕ, (∀ j, 1 ≤ n j) → Tendsto m atTop atTop →
      Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) →
      Tendsto (fun j => likelihoodPrice d (longNull d (n j) (m j)) / √((n j : ℝ) / m j)) atTop
        (𝓝 √(Real.pi / Real.exp 1)) := by
  refine ⟨fun n m x hx => LongHorizon.ratio_le_two hd0 hd1 m x hx,
    fun n m hm => LongHorizon.likelihoodPrice_le hd0 hd1 hm, fun n m hn hm hmn => ?_⟩
  exact LongHorizon.tendsto_likelihoodPrice hd0 hd1 hn hm hmn


end

end OnePriceHistoryVersusEveryRisk
