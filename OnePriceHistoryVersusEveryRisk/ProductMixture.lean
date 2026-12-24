/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Realization

/-!
# Mixtures of product laws

The word law `∫ B_{n,u} dν(u)` for a probability measure `ν` on `[0,1]`: it is exchangeable, its
conditional entropy is at least the mean binary entropy, and the down fraction under it is close in
law to `ν`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {n : ℕ} {q H : ℝ} {ν : Measure ℝ}

/-- The mixture `∫ B_{n,u} dν(u)` of product laws. -/
def mixLaw (ν : Measure ℝ) (n : ℕ) (x : Fin n → Bool) : ℝ := ∫ u, iidMass u x ∂ν

lemma ae_mem_unitIcc (h : ν (Set.Icc 0 1)ᶜ = 0) : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := h

lemma integrable_unit_of_continuous [IsFiniteMeasure ν] (h : ν (Set.Icc 0 1)ᶜ = 0) {f : ℝ → ℝ}
    (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C ((ae_mem_unitIcc h).mono hC)

lemma continuous_iidMass (x : Fin n → Bool) : Continuous fun u => iidMass u x := by
  unfold iidMass; fun_prop

lemma mixLaw_nonneg (h : ν (Set.Icc 0 1)ᶜ = 0) (x : Fin n → Bool) : 0 ≤ mixLaw ν n x :=
  integral_nonneg_of_ae ((ae_mem_unitIcc h).mono fun _ hu => iidMass_nonneg hu.1 hu.2 x)

/-- Expectations under the mixture are averages of expectations under the product laws. -/
lemma sum_mixLaw_mul [IsFiniteMeasure ν] (h : ν (Set.Icc 0 1)ᶜ = 0) (f : (Fin n → Bool) → ℝ) :
    ∑ x, mixLaw ν n x * f x = ∫ u, ∑ x, iidMass u x * f x ∂ν := by
  rw [integral_finsetSum (f := fun x u => iidMass u x * f x) _ fun x _ =>
    integrable_unit_of_continuous h ((continuous_iidMass x).mul continuous_const)]
  exact Finset.sum_congr rfl fun x _ => (integral_mul_const _ _).symm

lemma isWordLaw_mixLaw [IsProbabilityMeasure ν] (h : ν (Set.Icc 0 1)ᶜ = 0) :
    IsWordLaw (mixLaw ν n) := by
  refine ⟨mixLaw_nonneg h, ?_⟩
  have := sum_mixLaw_mul h fun _ : Fin n → Bool => 1
  simpa [sum_iidMass] using this

lemma isExchangeable_iidMass (u : ℝ) : IsExchangeable (iidMass u : (Fin n → Bool) → ℝ) := by
  intro σ x
  simp only [iidMass_eq_prod, Function.comp_apply]
  exact Equiv.prod_comp σ fun i => coinMass u (x i)

lemma isExchangeable_mixLaw : IsExchangeable (mixLaw ν n) := fun σ x => by
  unfold mixLaw; simp_rw [isExchangeable_iidMass _ σ x]

lemma firstMean_mixLaw [IsProbabilityMeasure ν] (h : ν (Set.Icc 0 1)ᶜ = 0) :
    firstMean (mixLaw ν (n + 1)) = ∫ u, u ∂ν := by
  have h1 := sum_mixLaw_mul h fun x : Fin (n + 1) → Bool => if x 0 = true then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1
  refine h1.trans (integral_congr_ae (Eventually.of_forall fun u => ?_))
  exact firstMean_iidMass (n := n) u

/-- The conditional entropy of the last letter under the mixture is at least the mean of the binary
entropy: condition in addition on the parameter. -/
lemma integral_binEntropy_le_nextEntropy [IsProbabilityMeasure ν] (h : ν (Set.Icc 0 1)ᶜ = 0) :
    ∫ u, Real.binEntropy u ∂ν ≤ nextEntropy (mixLaw ν (n + 1)) := by
  have hc : ∀ s : Fin n → Bool, Continuous fun u => pairEntropy
      (iidMass u (Fin.snoc s true : Fin (n + 1) → Bool))
      (iidMass u (Fin.snoc s false : Fin (n + 1) → Bool)) := fun s =>
    continuous_pairEntropy.comp ((continuous_iidMass _).prodMk (continuous_iidMass _))
  have h1 : ∀ u, Real.binEntropy u = ∑ s : Fin n → Bool, pairEntropy
      (iidMass u (Fin.snoc s true : Fin (n + 1) → Bool))
      (iidMass u (Fin.snoc s false : Fin (n + 1) → Bool)) := fun u => by
    rw [← nextEntropy_eq_sum, nextEntropy_iidMass]
  simp_rw [h1]
  rw [integral_finsetSum _ fun s _ => integrable_unit_of_continuous h (hc s), nextEntropy_eq_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  exact integral_pairEntropy_le (integrable_unit_of_continuous h (continuous_iidMass _))
    (integrable_unit_of_continuous h (continuous_iidMass _))
    ((ae_mem_unitIcc h).mono fun _ hu => iidMass_nonneg hu.1 hu.2 _)
    ((ae_mem_unitIcc h).mono fun _ hu => iidMass_nonneg hu.1 hu.2 _) (integrable_unit_of_continuous h (hc s))

/-- The smoothed mixture `(1 - t) ∫ B_{n,u} dν(u) + t B_{n,q}`. -/
def smoothLaw (ν : Measure ℝ) (q t : ℝ) (n : ℕ) (x : Fin n → Bool) : ℝ :=
  (1 - t) * mixLaw ν n x + t * iidMass q x

/-- **Realizing product windows.** For `ν ∈ ℱ(q,H)` and `0 < t ≤ 1` the smoothed mixture on words of
length `n + 1` is the prefix law of a source in `𝒜(q,H)`. If `H > 0` this source can be chosen mixing
and Markov of order at most `n + 1` with positive transitions. -/
theorem exists_source_smoothLaw (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) (hν : Feasible q H ν) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ μ ∈ sources q H, prefixLaw μ (n + 1) = smoothLaw ν q t (n + 1) ∧
      (0 < H → μ ∈ markovSources q H (n + 1)) := by
  obtain ⟨hνp, hν0, hνq, hνH⟩ := hν
  have hb := isWordLaw_iidMass (n := n + 1) hq0.le hq1.le
  have hW : IsWordLaw (smoothLaw ν q t (n + 1)) := (isWordLaw_mixLaw hν0).mix hb ht0.le ht1
  have hpos : ∀ x, 0 < smoothLaw ν q t (n + 1) x := fun x =>
    add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (mixLaw_nonneg hν0 x))
      (mul_pos ht0 (iidMass_pos hq0 hq1 x))
  have hex : IsExchangeable (smoothLaw ν q t (n + 1)) := fun σ x => by
    unfold smoothLaw
    rw [isExchangeable_mixLaw σ x, isExchangeable_iidMass q σ x]
  have hmean : firstMean (smoothLaw ν q t (n + 1)) = q := by
    refine (firstMean_mix _ _ t).trans ?_
    rw [firstMean_mixLaw hν0, firstMean_iidMass, hνq]; ring
  have hJ : H ≤ nextEntropy (smoothLaw ν q t (n + 1)) := by
    refine le_trans ?_ (nextEntropy_mix_ge (mixLaw_nonneg hν0) hb.1 ht0.le ht1)
    have h1 := hνH.trans (integral_binEntropy_le_nextEntropy (n := n) hν0)
    rw [nextEntropy_iidMass]
    nlinarith
  rcases hH0.eq_or_lt with h0 | h0
  · obtain ⟨μ, hμ, he⟩ := exists_source_zero_entropy _ hW hex.isBalanced
      (isStronglyConnected_of_pos hpos) hmean
    exact ⟨μ, h0 ▸ hμ, he, fun h => absurd h0 h.ne⟩
  · obtain ⟨μ, hμ, he⟩ := exists_markovSource_of_exchangeable hW hpos hex h0 hJ
    rw [hmean] at hμ
    exact ⟨μ, hμ.1, he, fun _ => hμ⟩

/-! ## The down fraction under a product law -/

lemma downCount_cons_eq (b : Bool) (x : Fin n → Bool) :
    (downCount (Fin.cons b x : Fin (n + 1) → Bool) : ℝ) = (if b = true then 1 else 0) + downCount x := by
  have h : ∀ {k : ℕ} (y : Fin k → Bool), (downCount y : ℝ) = ∑ i, if y i = true then 1 else 0 := by
    intro k y; unfold downCount; rw [Finset.sum_boole]
  rw [h, h, Fin.sum_univ_succ]
  simp

lemma sum_iidMass_centered (u : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, iidMass u x * ((downCount x : ℝ) - n * u) = 0 := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    rw [sum_words_succ, Fintype.sum_bool, ← Finset.sum_add_distrib, ← ih]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [iidMass_cons, downCount_cons_eq, coinMass]
    push_cast; simp; ring

/-- The variance of the down count under a product law. -/
lemma sum_iidMass_sq (u : ℝ) (n : ℕ) :
    ∑ x : Fin n → Bool, iidMass u x * ((downCount x : ℝ) - n * u) ^ 2 = n * (u * (1 - u)) := by
  induction n with
  | zero => simp [downCount]
  | succ n ih =>
    have h1 := sum_iidMass u n
    have h : ∀ x : Fin n → Bool, iidMass u (Fin.cons true x : Fin (n + 1) → Bool) *
          ((downCount (Fin.cons true x : Fin (n + 1) → Bool) : ℝ) - (n + 1 : ℕ) * u) ^ 2 +
        iidMass u (Fin.cons false x : Fin (n + 1) → Bool) *
          ((downCount (Fin.cons false x : Fin (n + 1) → Bool) : ℝ) - (n + 1 : ℕ) * u) ^ 2 =
        iidMass u x * ((downCount x : ℝ) - n * u) ^ 2 + iidMass u x * (u * (1 - u)) := by
      intro x
      simp only [iidMass_cons, downCount_cons_eq, coinMass]
      push_cast; simp; ring
    rw [sum_words_succ, Fintype.sum_bool, ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun x _ => h x, Finset.sum_add_distrib, ih, ← Finset.sum_mul, h1]
    push_cast; ring

/-- Uniform law of large numbers: for a bounded continuous `f`, the mean of `f(K/n)` under `B_{n,u}` is
within `ε` of `f(u)` for all large `n`, uniformly in `u ∈ [0,1]`. -/
lemma exists_forall_abs_sum_iidMass_sub_le (f : ℝ →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ u ∈ Set.Icc (0 : ℝ) 1,
      |∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) - f u| ≤ ε := by
  obtain ⟨δ, hδ, hf⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      f.continuous.continuousOn) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (4 * ‖f‖ / (ε * δ ^ 2)))
  refine ⟨N, fun n hn u hu => ?_⟩
  have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt (hN.trans_le hNn)
  have hn2 : 4 * ‖f‖ / (ε * δ ^ 2) < n := (le_max_right _ _).trans_lt (hN.trans_le hNn)
  have hn0 : (0 : ℝ) < n := by linarith
  have hB := isWordLaw_iidMass (n := n) hu.1 hu.2
  have hpt : ∀ x : Fin n → Bool, |f ((downCount x : ℝ) / n) - f u| ≤
      ε / 2 + 2 * ‖f‖ / (n * δ) ^ 2 * ((downCount x : ℝ) - n * u) ^ 2 := by
    intro x
    have hv : (downCount x : ℝ) / n ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast downCount_le x) hn0.le⟩
    by_cases hd : dist ((downCount x : ℝ) / n) u < δ
    · have := (hf _ hv _ hu hd).le
      rw [Real.dist_eq] at this
      have h2 : 0 ≤ 2 * ‖f‖ / (n * δ) ^ 2 * ((downCount x : ℝ) - n * u) ^ 2 := by positivity
      linarith
    · have h1 : |f ((downCount x : ℝ) / n) - f u| ≤ 2 * ‖f‖ := by
        have := f.dist_le_two_norm ((downCount x : ℝ) / n) u
        rwa [Real.dist_eq] at this
      have h2 : 1 ≤ ((downCount x : ℝ) - n * u) ^ 2 / (n * δ) ^ 2 := by
        rw [one_le_div (by positivity)]
        rw [Real.dist_eq, not_lt] at hd
        have h3 : n * δ ≤ |(downCount x : ℝ) - n * u| := by
          have : (downCount x : ℝ) - n * u = n * ((downCount x : ℝ) / n - u) := by field_simp
          rw [this, abs_mul, abs_of_pos hn0]
          exact mul_le_mul_of_nonneg_left hd hn0.le
        rw [← sq_abs ((downCount x : ℝ) - n * u)]
        exact pow_le_pow_left₀ (by positivity) h3 2
      have h4 : 2 * ‖f‖ ≤ 2 * ‖f‖ / (n * δ) ^ 2 * ((downCount x : ℝ) - n * u) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * ‖f‖ by positivity)
        calc 2 * ‖f‖ = 2 * ‖f‖ * 1 := (mul_one _).symm
          _ ≤ _ := this
          _ = _ := by ring
      linarith
  have h1 : ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) - f u =
      ∑ x : Fin n → Bool, iidMass u x * (f ((downCount x : ℝ) / n) - f u) := by
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hB.2, one_mul]
  rw [h1]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ x : Fin n → Bool, iidMass u x *
        (ε / 2 + 2 * ‖f‖ / (n * δ) ^ 2 * ((downCount x : ℝ) - n * u) ^ 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [abs_mul, abs_of_nonneg (hB.1 x)]
        exact mul_le_mul_of_nonneg_left (hpt x) (hB.1 x)
    _ = ε / 2 + 2 * ‖f‖ / (n * δ) ^ 2 * (n * (u * (1 - u))) := by
        rw [← sum_iidMass_sq u n, Finset.mul_sum]
        simp only [mul_add]
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hB.2, one_mul]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by ring
    _ ≤ ε / 2 + ε / 2 := by
        have h2 : u * (1 - u) ≤ 1 := by nlinarith [hu.1, hu.2]
        have h3 : 2 * ‖f‖ / (n * δ) ^ 2 * (n * (u * (1 - u))) ≤ 2 * ‖f‖ / (n * δ) ^ 2 * (n * 1) := by
          gcongr
        have h4 : 2 * ‖f‖ / (n * δ) ^ 2 * (n * 1) = 2 * ‖f‖ / (n * δ ^ 2) := by field_simp
        have h5 : 2 * ‖f‖ / (n * δ ^ 2) ≤ ε / 2 := by
          rw [div_lt_iff₀ (by positivity)] at hn2
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith
    _ = ε := by ring

end

end OnePriceHistoryVersusEveryRisk
