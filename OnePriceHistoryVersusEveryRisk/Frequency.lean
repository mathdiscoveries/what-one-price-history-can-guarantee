/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Windows
public import OnePriceHistoryVersusEveryRisk.ProductMixture

/-!
# Limits of the observed down fraction

The entropy bound on the down fraction, its possible weak limits, and the resulting bound on the worst
power by mixtures of product laws at every horizon.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The entropy bound (7): the block entropy of a word law is at most `log (n + 1)` plus `n` times the
mean binary entropy of the down fraction. -/
lemma wordEntropy_le {n : ℕ} (hn : 1 ≤ n) {P : (Fin n → Bool) → ℝ} (hP : IsWordLaw P) :
    wordEntropy P ≤
      Real.log (n + 1) + n * ∑ x, P x * Real.binEntropy ((downCount x : ℝ) / n) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  let Q : (Fin n → Bool) → ℝ := fun x => iidMass ((downCount x : ℝ) / n) x / (n + 1)
  have hu0 : ∀ x : Fin n → Bool, 0 ≤ (downCount x : ℝ) / n := fun x => by positivity
  have hu1 : ∀ x : Fin n → Bool, (downCount x : ℝ) / n ≤ 1 := fun x =>
    div_le_one_of_le₀ (by exact_mod_cast downCount_le x) hn0.le
  have hp1 : ∀ x : Fin n → Bool, 0 < ((downCount x : ℝ) / n) ^ downCount x := fun x => by
    rcases Nat.eq_zero_or_pos (downCount x) with h | h
    · simp [h]
    · have : (0 : ℝ) < downCount x := by exact_mod_cast h
      positivity
  have hsub : ∀ x : Fin n → Bool, 1 - (downCount x : ℝ) / n = ((n - downCount x : ℕ) : ℝ) / n := by
    intro x; rw [Nat.cast_sub (downCount_le x)]; field_simp
  have hp2 : ∀ x : Fin n → Bool, 0 < (1 - (downCount x : ℝ) / n) ^ (n - downCount x) := fun x => by
    rw [hsub]
    rcases Nat.eq_zero_or_pos (n - downCount x) with h | h
    · simp [h]
    · have : (0 : ℝ) < (n - downCount x : ℕ) := by exact_mod_cast h
      positivity
  have hQ0 : ∀ x, 0 < Q x := fun x => div_pos (mul_pos (hp1 x) (hp2 x)) (by positivity)
  have hlog : ∀ x, Real.log (Q x) =
      -(Real.log (n + 1) + n * Real.binEntropy ((downCount x : ℝ) / n)) := by
    intro x
    simp only [Q, iidMass]
    rw [Real.log_div (mul_pos (hp1 x) (hp2 x)).ne' (by positivity),
      Real.log_mul (hp1 x).ne' (hp2 x).ne', Real.log_pow, Real.log_pow,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    unfold Real.negMulLog
    have h1 : (n : ℝ) * ((downCount x : ℝ) / n) = downCount x := by field_simp
    have h2 : (n : ℝ) * (1 - (downCount x : ℝ) / n) = (n - downCount x : ℕ) := by
      rw [hsub]; field_simp
    linear_combination -Real.log ((downCount x : ℝ) / n) * h1 -
      Real.log (1 - (downCount x : ℝ) / n) * h2
  have hQsum : ∑ x, Q x ≤ 1 := by
    simp only [Q]
    rw [← Finset.sum_div, div_le_one (by positivity),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (n + 1))
        (g := fun x : Fin n → Bool => downCount x)
        fun x _ => Finset.mem_range.2 (Nat.lt_succ_of_le (downCount_le x))]
    calc _ ≤ ∑ _k ∈ Finset.range (n + 1), (1 : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk' : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
          have h0 : (0 : ℝ) ≤ (k : ℝ) / n := by positivity
          have h1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hk') hn0.le
          rw [← sum_iidMass ((k : ℝ) / n) n]
          refine (Finset.sum_congr rfl fun x hx => ?_).trans_le
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun x _ _ => iidMass_nonneg h0 h1 x)
          rw [(Finset.mem_filter.1 hx).2]
      _ = _ := by simp
  have hterm : ∀ x, Real.negMulLog (P x) ≤ -P x * Real.log (Q x) + (Q x - P x) := by
    intro x
    have := negMulLog_gibbs (hP.1 x) one_pos (hQ0 x)
    rwa [Real.log_one, mul_zero, zero_sub, one_mul, ← neg_mul] at this
  calc wordEntropy P ≤ ∑ x, (-P x * Real.log (Q x) + (Q x - P x)) :=
        Finset.sum_le_sum fun x _ => hterm x
    _ = ∑ x, (P x * Real.log (n + 1) + n * (P x * Real.binEntropy ((downCount x : ℝ) / n))) +
          (∑ x, Q x - 1) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hP.2]
        congr 1
        exact Finset.sum_congr rfl fun x _ => by rw [hlog]; ring
    _ ≤ _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hP.2, ← Finset.mul_sum]
        linarith

/-- The constraint on the down fraction at one horizon `n ≥ 1`. -/
lemma entropyRate_le_integral {q H : ℝ} {μ : Measure (ℕ → Bool)} (h : μ ∈ sources q H) {n : ℕ}
    (hn : 1 ≤ n) :
    H ≤ Real.log (n + 1) / n + ∫ w, Real.binEntropy (downFraction n w) ∂μ := by
  have := isProbabilityMeasure_of_mem h
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := (mul_le_wordEntropy h n).trans (wordEntropy_le hn (isWordLaw_prefixLaw (μ := μ) n))
  have h2 := integral_firstMoves (μ := μ) (n := n)
    fun x => Real.binEntropy ((downCount x : ℝ) / n)
  rw [← h2] at h1
  change _ ≤ _ + (n : ℝ) * ∫ w, Real.binEntropy (downFraction n w) ∂μ at h1
  rw [div_add' _ _ _ hn0.ne', le_div_iff₀ hn0]
  linarith

/-- The projection of the line onto `[0,1]`. -/
def clampUnit (u : ℝ) : ℝ := max 0 (min 1 u)

lemma continuous_clampUnit : Continuous clampUnit := by unfold clampUnit; fun_prop

lemma clampUnit_mem (u : ℝ) : clampUnit u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma clampUnit_of_mem {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) : clampUnit u = u := by
  rw [clampUnit, min_eq_right h1, max_eq_right h0]

/-- A continuous function of the clamped variable, as a bounded continuous function. -/
def clampBCF (g : ℝ → ℝ) (hg : Continuous g) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun u => g (clampUnit u))
    (hg.comp continuous_clampUnit)
    (Classical.choose ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn))
    fun u => Classical.choose_spec ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hg.continuousOn) _ (clampUnit_mem u)

lemma clampBCF_apply (g : ℝ → ℝ) (hg : Continuous g) (u : ℝ) : clampBCF g hg u = g (clampUnit u) :=
  rfl

theorem frequency_limits_proof (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    (∀ (A : ℕ → Measure (ℕ → Bool)) (k : ℕ → ℕ) (ν : Measure ℝ), StrictMono k →
      (∀ j, A j ∈ sources q H) → IsProbabilityMeasure ν →
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
        (𝓝 (∫ u, f u ∂ν))) → Feasible q H ν) ∧
    ∀ ν, Feasible q H ν → ∃ A : ℕ → Measure (ℕ → Bool), (∀ n, A n ∈ sources q H) ∧
      (0 < H → ∀ n, 1 ≤ n → A n ∈ markovSources q H n) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ w, f (downFraction n w) ∂(A n)) atTop
        (𝓝 (∫ u, f u ∂ν)) := by
  constructor
  · intro A k ν hk hA hν hlim
    have hkinf : Tendsto k atTop atTop := hk.tendsto_atTop
    have hprob : ∀ j, IsProbabilityMeasure (A j) := fun j => isProbabilityMeasure_of_mem (hA j)
    have hclamp : ∀ n w, clampUnit (downFraction n w) = downFraction n w := fun n w =>
      clampUnit_of_mem (downFraction_nonneg n w) (downFraction_le_one n w)
    -- the support
    have hsupp : ν (Set.Icc 0 1)ᶜ = 0 := by
      have hg : Continuous fun u : ℝ => min 1 |u - clampUnit u| := by
        have := continuous_clampUnit; fun_prop
      let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup _ hg 1 fun u => by
        rw [Real.norm_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _
      have h1 := hlim g
      have h2 : ∀ j, ∫ w, g (downFraction (k j) w) ∂(A j) = 0 := by
        intro j
        refine integral_eq_zero_of_ae (Eventually.of_forall fun w => ?_)
        change min 1 |downFraction (k j) w - clampUnit (downFraction (k j) w)| = 0
        rw [hclamp]; simp
      simp only [h2] at h1
      have h3 : ∫ u, g u ∂ν = 0 := (tendsto_nhds_unique h1 tendsto_const_nhds)
      have h4 := (integral_eq_zero_iff_of_nonneg
        (fun u => le_min zero_le_one (abs_nonneg _) : 0 ≤ (g : ℝ → ℝ)) (g.integrable ν)).1 h3
      have h5 : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by
        filter_upwards [h4] with u hu
        have hu : min 1 |u - clampUnit u| = 0 := hu
        have h6 : |u - clampUnit u| = 0 := by
          rcases min_choice 1 |u - clampUnit u| with h | h
          · rw [h] at hu; norm_num at hu
          · rw [← h]; exact hu
        rw [abs_eq_zero, sub_eq_zero] at h6
        rw [h6]; exact clampUnit_mem u
      exact h5
    have hae := ae_mem_unitIcc hsupp
    have hint : ∀ (g : ℝ → ℝ) (hg : Continuous g),
        Tendsto (fun j => ∫ w, g (downFraction (k j) w) ∂(A j)) atTop (𝓝 (∫ u, g u ∂ν)) := by
      intro g hg
      have h1 := hlim (clampBCF g hg)
      simp only [clampBCF_apply, hclamp] at h1
      have h2 : ∫ u, g (clampUnit u) ∂ν = ∫ u, g u ∂ν := by
        refine integral_congr_ae ?_
        filter_upwards [hae] with u hu
        rw [clampUnit_of_mem hu.1 hu.2]
      rwa [h2] at h1
    refine ⟨hν, hsupp, ?_, ?_⟩
    · refine tendsto_nhds_unique (hint (fun u => u) continuous_id) (tendsto_const_nhds.congr' ?_)
      filter_upwards [hkinf.eventually_ge_atTop 1] with j hj
      rw [integral_downFraction (measurePreserving_of_mem (hA j)) hj, (hA j).2.2.1]
    · have h1 := hint _ Real.binEntropy_continuous
      have h2 : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
        have h3 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
          simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
        have h4 : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
        have h5 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 1) := by
          have h6 := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).const_add 1
          rw [add_zero] at h6
          refine h6.congr' ?_
          filter_upwards [eventually_gt_atTop 0] with n hn
          have : (0 : ℝ) < n := by exact_mod_cast hn
          field_simp
        have h7 := (h3.comp h4).mul h5
        rw [zero_mul] at h7
        refine h7.congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (0 : ℝ) < n := by exact_mod_cast hn
        simp only [Function.comp_apply]
        field_simp
      have h3 := (h2.comp hkinf).add h1
      rw [zero_add] at h3
      refine ge_of_tendsto h3 ?_
      filter_upwards [hkinf.eventually_ge_atTop 1] with j hj
      exact entropyRate_le_integral (hA j) hj
  · intro ν hν
    have ht : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) ∧ 1 / ((n : ℝ) + 1) ≤ 1 := fun n =>
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    have hex : ∀ n : ℕ, ∃ μ ∈ sources q H, (0 < H → 1 ≤ n → μ ∈ markovSources q H n) ∧
        (1 ≤ n → prefixLaw μ n = smoothLaw ν q (1 / ((n : ℝ) + 1)) n) := by
      intro n
      cases n with
      | zero =>
        obtain ⟨μ, hμ, -, -⟩ := exists_source_smoothLaw (n := 0) hq0 hq1 hH0 hH1 hν (ht 0).1 (ht 0).2
        exact ⟨μ, hμ, fun _ h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
      | succ n =>
        obtain ⟨μ, hμ, he, hm⟩ := exists_source_smoothLaw (n := n) hq0 hq1 hH0 hH1 hν
          (ht (n + 1)).1 (ht (n + 1)).2
        exact ⟨μ, hμ, fun h _ => hm h, fun _ => he⟩
    choose A hA hAm hAe using hex
    refine ⟨A, hA, fun h n hn => hAm n h hn, fun f => ?_⟩
    obtain ⟨hνp, hν0, -, -⟩ := hν
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_forall_abs_sum_iidMass_sub_le f (show 0 < ε / 3 by positivity)
    have ht0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * (2 * ‖f‖)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (2 * ‖f‖)
    obtain ⟨N', hN'⟩ := (Metric.tendsto_atTop.1 ht0) (ε / 3) (by positivity)
    refine ⟨max 1 (max N N'), fun n hn => ?_⟩
    have hn1 : 1 ≤ n := (le_max_left _ _).trans hn
    have hnN : N ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
    have hnN' : N' ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
    have := isProbabilityMeasure_of_mem (hA n)
    have h1 := integral_firstMoves (μ := A n) (n := n) fun x => f ((downCount x : ℝ) / n)
    set t := 1 / ((n : ℝ) + 1) with htdef
    have h2 : ∑ x, prefixLaw (A n) n x * f ((downCount x : ℝ) / n) =
        (1 - t) * ∫ u, ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) ∂ν +
          t * ∑ x : Fin n → Bool, iidMass q x * f ((downCount x : ℝ) / n) := by
      rw [hAe n hn1, ← sum_mixLaw_mul hν0, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by unfold smoothLaw; ring
    change dist (∫ w, f ((downCount (firstMoves n w) : ℝ) / n) ∂(A n)) _ < ε
    rw [h1, h2]
    have hcont : Continuous fun u => ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) :=
      continuous_finsetSum _ fun x _ => (continuous_iidMass x).mul continuous_const
    have h3 : |∫ u, ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) ∂ν - ∫ u, f u ∂ν| ≤
        ε / 3 := by
      rw [← integral_sub (integrable_unit_of_continuous hν0 hcont) (f.integrable ν)]
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := ε / 3)
        (f := fun u => ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) - f u)
        ((ae_mem_unitIcc hν0).mono fun u hu => hN n hnN u hu)
      simpa using this
    have hbd : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        |∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n)| ≤ ‖f‖ := by
      intro u hu
      have hB := isWordLaw_iidMass (n := n) hu.1 hu.2
      calc _ ≤ ∑ x : Fin n → Bool, |iidMass u x * f ((downCount x : ℝ) / n)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Fin n → Bool, iidMass u x * ‖f‖ := by
            refine Finset.sum_le_sum fun x _ => ?_
            rw [abs_mul, abs_of_nonneg (hB.1 x)]
            exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (hB.1 x)
        _ = ‖f‖ := by rw [← Finset.sum_mul, hB.2, one_mul]
    have h4 : |∫ u, ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) ∂ν| ≤ ‖f‖ := by
      have := norm_integral_le_of_norm_le_const (μ := ν) (C := ‖f‖)
        (f := fun u => ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n))
        ((ae_mem_unitIcc hν0).mono hbd)
      simpa using this
    have h5 := hbd q ⟨hq0.le, hq1.le⟩
    have h6 := hN' n hnN'
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at h6
    have ht0' := (ht n).1
    set a := ∫ u, ∑ x : Fin n → Bool, iidMass u x * f ((downCount x : ℝ) / n) ∂ν
    set b := ∑ x : Fin n → Bool, iidMass q x * f ((downCount x : ℝ) / n)
    have h7 : |t * (b - a)| ≤ t * (2 * ‖f‖) := by
      rw [abs_mul, abs_of_pos ht0']
      refine mul_le_mul_of_nonneg_left ?_ ht0'.le
      exact (abs_sub _ _).trans (by linarith)
    rw [Real.dist_eq, show (1 - t) * a + t * b - ∫ u, f u ∂ν =
      (a - ∫ u, f u ∂ν) + t * (b - a) by ring]
    calc _ ≤ |a - ∫ u, f u ∂ν| + |t * (b - a)| := abs_add_le _ _
      _ < ε := by linarith

/-- **A source can show an exact product window.** For `0 < q < 1` and `0 ≤ H ≤ h(q)`, at every horizon
some source in `𝒜(q,H)` has the prefix law `B_{n,q}`. -/
lemma sources_nonempty {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) (n : ℕ) :
    ∃ μ ∈ sources q H, ∀ x : Fin n → Bool, prefixLaw μ n x = iidMass q x := by
  have hν : Feasible q H (Measure.dirac q) := by
    refine ⟨inferInstance, ?_, by simp, by simpa using hH1⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hq0.le, hq1.le]
  cases n with
  | zero =>
    obtain ⟨μ, hμ, -, -⟩ := exists_source_smoothLaw (n := 0) hq0 hq1 hH0 hH1 hν one_pos le_rfl
    have := isProbabilityMeasure_of_mem hμ
    exact ⟨μ, hμ, fun x => by rw [prefixLaw_zero]; simp [iidMass_eq_prod]⟩
  | succ n =>
    obtain ⟨μ, hμ, he, -⟩ := exists_source_smoothLaw (n := n) hq0 hq1 hH0 hH1 hν one_pos le_rfl
    exact ⟨μ, hμ, fun x => by rw [he]; simp [smoothLaw]⟩

lemma markovSources_nonempty {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 < H)
    (hH1 : H ≤ Real.binEntropy q) {n : ℕ} (hn : 1 ≤ n) : (markovSources q H n).Nonempty := by
  have hν : Feasible q H (Measure.dirac q) := by
    refine ⟨inferInstance, ?_, by simp, by simpa using hH1⟩
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp [hq0.le, hq1.le]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨μ, -, -, hm⟩ := exists_source_smoothLaw (n := n) hq0 hq1 hH0.le hH1 hν one_pos le_rfl
  exact ⟨μ, hm hH0⟩

/-- Let the smoothing weight tend to zero at a fixed horizon: if a class contains sources with every
smoothed mixture (`0 < t ≤ 1`) as their prefix law, its worst power is at most the power under the
mixture itself. -/
lemma worstPower_le_of_smoothLaw {q : ℝ} {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hν : ν (Set.Icc 0 1)ᶜ = 0) {n : ℕ}
    (𝓑 : Set (Measure (ℕ → Bool)))
    (h𝓑 : ∀ t : ℝ, 0 < t → t ≤ 1 → ∃ μ ∈ 𝓑, prefixLaw μ n = smoothLaw ν q t n)
    (φ : (Fin n → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    worstPower 𝓑 φ ≤ ∫ u, ∑ x, iidMass u x * φ x ∂ν := by
  have hbdd : BddBelow {r | ∃ μ ∈ 𝓑, r = ∑ x, prefixLaw μ n x * φ x} := by
    refine ⟨0, ?_⟩
    rintro _ ⟨μ, -, rfl⟩
    exact Finset.sum_nonneg fun x _ => mul_nonneg (prefixLaw_nonneg μ n x) (hφ x).1
  set a := ∫ u, ∑ x, iidMass u x * φ x ∂ν with ha
  set b := ∑ x : Fin n → Bool, iidMass q x * φ x
  have hle : ∀ k : ℕ, worstPower 𝓑 φ ≤
      (1 - 1 / ((k : ℝ) + 1)) * a + 1 / ((k : ℝ) + 1) * b := by
    intro k
    obtain ⟨μ, hμ, he⟩ := h𝓑 (1 / ((k : ℝ) + 1)) (by positivity)
      (by rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
    refine (csInf_le hbdd ⟨μ, hμ, rfl⟩).trans (le_of_eq ?_)
    rw [he, ha, ← sum_mixLaw_mul hν, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by unfold smoothLaw; ring
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := ((ht.const_sub 1).mul_const a).add (ht.mul_const b)
  simp only [sub_zero, one_mul, zero_mul, add_zero] at h1
  exact ge_of_tendsto' h1 hle

/-- At every horizon the worst power is at most the power under any admissible mixture of product
laws. -/
lemma worstPower_sources_le {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) {ν : Measure ℝ} (hν : Feasible q H ν) {n : ℕ} (hn : 1 ≤ n)
    (φ : (Fin n → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    worstPower (sources q H) φ ≤ ∫ u, ∑ x, iidMass u x * φ x ∂ν := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := hν.1
  refine worstPower_le_of_smoothLaw (q := q) hν.2.1 _ (fun t ht0 ht1 => ?_) φ hφ
  obtain ⟨μ, hμ, he, -⟩ := exists_source_smoothLaw (n := n) hq0 hq1 hH0 hH1 hν ht0 ht1
  exact ⟨μ, hμ, he⟩

/-- The same bound for the restricted alternatives, when `H > 0`. -/
lemma worstPower_markovSources_le {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 < H)
    (hH1 : H ≤ Real.binEntropy q) {ν : Measure ℝ} (hν : Feasible q H ν) {n : ℕ} (hn : 1 ≤ n)
    (φ : (Fin n → Bool) → ℝ) (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    worstPower (markovSources q H n) φ ≤ ∫ u, ∑ x, iidMass u x * φ x ∂ν := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have := hν.1
  refine worstPower_le_of_smoothLaw (q := q) hν.2.1 _ (fun t ht0 ht1 => ?_) φ hφ
  obtain ⟨μ, -, he, hm⟩ := exists_source_smoothLaw (n := n) hq0 hq1 hH0.le hH1 hν ht0 ht1
  exact ⟨μ, hm hH0, he⟩

end

end OnePriceHistoryVersusEveryRisk
