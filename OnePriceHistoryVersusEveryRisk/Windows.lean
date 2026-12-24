/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Realization

/-!
# The exact set of finite windows

Which laws on words of a fixed length are prefix laws of a source with given down frequency and entropy
rate, their closure, and the Markov realizations.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The balanced probability laws with first mean `q` and conditional entropy at least `H` form a closed
set. -/
lemma isClosed_windows (n : ℕ) (q H : ℝ) :
    IsClosed {P : (Fin (n + 1) → Bool) → ℝ |
      IsWordLaw P ∧ IsBalanced P ∧ firstMean P = q ∧ H ≤ nextEntropy P} := by
  have h1 : IsClosed {P : (Fin (n + 1) → Bool) → ℝ | IsWordLaw P} := by
    have e : {P : (Fin (n + 1) → Bool) → ℝ | IsWordLaw P} =
        (⋂ x, {P | 0 ≤ P x}) ∩ {P | ∑ x, P x = 1} := by
      ext P; simp [IsWordLaw]
    rw [e]
    exact (isClosed_iInter fun x => isClosed_le continuous_const (continuous_apply x)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have h2 : IsClosed {P : (Fin (n + 1) → Bool) → ℝ | IsBalanced P} := by
    have e : {P : (Fin (n + 1) → Bool) → ℝ | IsBalanced P} = ⋂ u : Fin n → Bool,
        {P | P (Fin.snoc u true) + P (Fin.snoc u false) =
          P (Fin.cons true u) + P (Fin.cons false u)} := by
      ext P; simp [isBalanced_iff]
    rw [e]
    exact isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop)
  have h3 : IsClosed {P : (Fin (n + 1) → Bool) → ℝ | firstMean P = q} := by
    refine isClosed_eq ?_ continuous_const
    unfold firstMean
    exact continuous_finsetSum _ fun x _ => by split_ifs <;> fun_prop
  exact h1.inter (h2.inter (h3.inter (isClosed_le continuous_const continuous_nextEntropy)))

theorem finite_windows_proof (n : ℕ) (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    {P : (Fin (n + 1) → Bool) → ℝ | ∃ μ ∈ sources q H, P = prefixLaw μ (n + 1)} =
        {P | IsWordLaw P ∧ IsBalanced P ∧ IsStronglyConnected P ∧ firstMean P = q ∧
          H ≤ nextEntropy P} ∧
      closure {P : (Fin (n + 1) → Bool) → ℝ | ∃ μ ∈ sources q H, P = prefixLaw μ (n + 1)} =
        {P | IsWordLaw P ∧ IsBalanced P ∧ firstMean P = q ∧ H ≤ nextEntropy P} ∧
      (0 < H → ∀ P : (Fin (n + 1) → Bool) → ℝ, IsWordLaw P → IsBalanced P →
        IsStronglyConnected P → firstMean P = q → H ≤ nextEntropy P →
        ∃ μ ∈ sources q H, prefixLaw μ (n + 1) = P ∧ ∃ k, IsMarkovOfOrder k μ) ∧
      (0 < H → ∀ P : (Fin (n + 1) → Bool) → ℝ, IsWordLaw P → (∀ x, 0 < P x) →
        IsExchangeable P → firstMean P = q → H ≤ nextEntropy P →
        ∃ μ ∈ markovSources q H (n + 1), prefixLaw μ (n + 1) = P) := by
  have hreal : ∀ P : (Fin (n + 1) → Bool) → ℝ, IsWordLaw P → IsBalanced P →
      IsStronglyConnected P → firstMean P = q → H ≤ nextEntropy P →
      ∃ μ ∈ sources q H, prefixLaw μ (n + 1) = P := by
    intro P hP hb hc hq hH
    rcases hH0.eq_or_lt with h | h
    · rw [← h]; exact exists_source_zero_entropy P hP hb hc hq
    · obtain ⟨μ, hμ, he, -⟩ := exists_source_of_pos hP hb hc h hH
      exact ⟨μ, hq ▸ hμ, he⟩
  have hset : {P : (Fin (n + 1) → Bool) → ℝ | ∃ μ ∈ sources q H, P = prefixLaw μ (n + 1)} =
      {P | IsWordLaw P ∧ IsBalanced P ∧ IsStronglyConnected P ∧ firstMean P = q ∧
        H ≤ nextEntropy P} := by
    ext P
    constructor
    · rintro ⟨μ, hμ, rfl⟩
      exact prefixLaw_mem_windows hμ n
    · rintro ⟨h1, h2, h3, h4, h5⟩
      obtain ⟨μ, hμ, he⟩ := hreal P h1 h2 h3 h4 h5
      exact ⟨μ, hμ, he.symm⟩
  refine ⟨hset, ?_, ?_, ?_⟩
  · rw [hset]
    refine Set.Subset.antisymm (closure_minimal ?_ (isClosed_windows n q H)) ?_
    · rintro P ⟨h1, h2, -, h4, h5⟩
      exact ⟨h1, h2, h4, h5⟩
    · rintro P ⟨h1, h2, h4, h5⟩
      let t : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
      have ht0 : ∀ k, 0 < t k := fun k => by positivity
      have ht1 : ∀ k, t k ≤ 1 := fun k => by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have hB := isWordLaw_iidMass (n := n + 1) hq0.le hq1.le
      have hlim : Tendsto (fun k => fun x : Fin (n + 1) → Bool =>
          (1 - t k) * P x + t k * iidMass q x) atTop (𝓝 P) := by
        rw [tendsto_pi_nhds]
        intro x
        have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have := ((ht.const_sub 1).mul_const (P x)).add (ht.mul_const (iidMass q x))
        simpa using this
      refine mem_closure_of_tendsto hlim (Eventually.of_forall fun k => ?_)
      have hmix := nextEntropy_mix_ge h1.1 hB.1 (ht0 k).le (ht1 k)
      rw [nextEntropy_iidMass] at hmix
      refine ⟨h1.mix hB (ht0 k).le (ht1 k), h2.mix (isBalanced_iidMass q) _,
        isStronglyConnected_of_pos fun x => ?_, ?_, ?_⟩
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht1 k]) (h1.1 x))
          (mul_pos (ht0 k) (iidMass_pos hq0 hq1 x))
      · rw [firstMean_mix, h4, firstMean_iidMass]; ring
      · refine le_trans ?_ hmix
        have := ht0 k
        have := ht1 k
        nlinarith
  · intro hH P h1 h2 h3 h4 h5
    obtain ⟨μ, hμ, he, hk⟩ := exists_source_of_pos h1 h2 h3 hH h5
    exact ⟨μ, h4 ▸ hμ, he, hk⟩
  · intro hH P h1 h2 h3 h4 h5
    obtain ⟨μ, hμ, he⟩ := exists_markovSource_of_exchangeable h1 h2 h3 hH h5
    exact ⟨μ, h4 ▸ hμ, he⟩

end

end OnePriceHistoryVersusEveryRisk
