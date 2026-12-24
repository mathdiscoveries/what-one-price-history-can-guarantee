/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Power

/-!
# Main theorems

The compared theorems, with the same statements as in `Challenge.lean`. Each proof assembles results
of the modules imported here.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-! ## The main theorem -/

/-- **Sharp worst-case power from one price history.** Fix `0 < d < 1`.

1. Let `0 < q < 1`, `0 ≤ H ≤ h(q)` and let the levels have limit `α ∈ [0,1)` and exponent
   `c ∈ [0,∞]`. Outside the critical case, the best guaranteed rejection probability over `𝒜(q,H)`
   converges, for each type of test and for each of the two nulls, to the minimum of `∫ f_s dν` over
   `ℱ(q,H)`. That minimum is the cost of a mixture of at most three down frequencies: `0`, some
   `u₁ ∈ (0,z]` and, when its weight is not zero, some `u₂ ∈ (z,1]`.
2. For every `α ∈ (d,1)` all three can be necessary for deterministic tests: for some `q` and `H`,
   every minimizer gives positive mass to `{0}`, to `(0,d]` and to `(d,1]`. A positive limiting level
   has cutoff `z = d`.
3. One sequence of deterministic p-values, valid for the risk-averse null at every horizon and chosen
   before `q`, `H` and the levels, has worst-case power whose difference from the best guaranteed
   power of deterministic tests tends to zero. This includes the critical case. -/
theorem worst_case_power (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ (det : Bool) (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
      H ≤ Real.binEntropy q → Levels a α c → ¬ Critical d q H c →
      Tendsto (fun n => bestPower det (monotoneNull d n) (sources q H) (a n)) atTop
        (𝓝 (mixValue det α (cutoff d c) q H)) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q H) (a n)) atTop
        (𝓝 (mixValue det α (cutoff d c) q H)) ∧
      ∃ w₀ w₁ w₂ u₁ u₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        0 < u₁ ∧ u₁ ≤ cutoff d c ∧ 0 ≤ u₂ ∧ u₂ ≤ 1 ∧ (w₂ = 0 ∨ cutoff d c < u₂) ∧
        w₁ * u₁ + w₂ * u₂ = q ∧
        H ≤ w₁ * Real.binEntropy u₁ + w₂ * Real.binEntropy u₂ ∧
        mixValue det α (cutoff d c) q H =
          w₀ * cost det α (cutoff d c) 0 + w₁ * cost det α (cutoff d c) u₁ +
            w₂ * cost det α (cutoff d c) u₂) ∧
    (∀ α : ℝ, d < α → α < 1 → ∃ q H : ℝ, 0 < q ∧ q < 1 ∧ 0 ≤ H ∧ H ≤ Real.binEntropy q ∧
      ∀ ν, Feasible q H ν → ∫ u, cost true α d u ∂ν = mixValue true α d q H →
        0 < ν {0} ∧ 0 < ν (Set.Ioc 0 d) ∧ 0 < ν (Set.Ioc d 1)) ∧
    (∃ p : ∀ n : ℕ, (Fin n → Bool) → ℝ, (∀ n, IsPValue (monotoneNull d n) (p n)) ∧
      ∀ (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
        H ≤ Real.binEntropy q → Levels a α c →
        Tendsto (fun n => worstPower (sources q H) (fun x => if p n x ≤ a n then 1 else 0) -
          bestPower true (monotoneNull d n) (sources q H) (a n)) atTop (𝓝 0)) := by
  refine ⟨fun det q H α c a hq0 hq1 hH0 hH1 ha hcr => ?_, fun α hdα hα1 => ?_,
    fun n x => univP true d n x 0, fun n => ?_, fun q H α c a hq0 hq1 hH0 hH1 ha => ?_⟩
  · have h := (limit_sources hd0 hd1 det hq0 hq1 hH0 hH1 ha).2
    have hV : ∀ n, limitValue det d q H α c a n = mixValue det α (cutoff d c) q H :=
      fun n => by rw [limitValue, ite_eq_right hcr]
    simp_rw [hV] at h
    have hz := le_cutoff (c := c) hd0 hd1
    obtain ⟨w₀, w₁, w₂, u₁, u₂, h0, h1, h2, hw, hu1, hu1z, hu2, hu21, hu2z, hmin⟩ :=
      three_frequencies_suffice_proof det α (cutoff d c) q H ha.2.1 ha.2.2.1 (hd0.trans_le hz)
        (cutoff_le_one hd0 hd1) hq0 hq1 hH0 hH1
    refine ⟨tendsto_of_sub (h _ (between_monotoneNull hd0 hd1)),
      tendsto_of_sub (h _ (between_powerNull hd0 hd1)),
      w₀, w₁, w₂, u₁, u₂, h0, h1, h2, hw, hu1, hu1z, hu2, hu21, hu2z, ?_, ?_, ?_⟩
    · have := hmin.1.2.2.1
      rw [integral_pointMix h0 h1 h2 _ _ _ fun u => u] at this
      linarith
    · have := hmin.1.2.2.2
      rw [integral_pointMix h0 h1 h2] at this
      simpa using this
    · rw [← hmin.2, integral_pointMix h0 h1 h2]
  · obtain ⟨vs, hvs, -⟩ := (threshold_function_proof d hd0 hd1).2.2.2.2.2 α hdα hα1
    obtain ⟨⟨⟨q, H⟩, hQ⟩, h⟩ := three_frequencies_necessary_proof d α vs hd0 hdα hα1
      (Or.inr ⟨hdα, hvs⟩)
    obtain ⟨hq0, hq1, hH0, hH1, w₀, w₁, w₂, h0, h1, h2, -, huniq⟩ := h q H hQ
    refine ⟨q, H, hq0, hq1, hH0, hH1, fun ν hν hcost => ?_⟩
    rw [(huniq ν).1 ⟨hν, hcost⟩]
    have key : ∀ s : Set ℝ, MeasurableSet s → ((0 : ℝ) ∈ s ∨ d ∈ s ∨ vs ∈ s) →
        0 < pointMix w₀ w₁ w₂ 0 d vs s := by
      intro s hs hmem
      simp only [pointMix, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
        Measure.dirac_apply' _ hs, smul_eq_mul]
      rcases hmem with h | h | h
      · refine lt_of_lt_of_le ?_ (le_self_add.trans le_self_add)
        simpa [h] using h0
      · refine lt_of_lt_of_le ?_ (le_add_self.trans le_self_add)
        simpa [h] using h1
      · refine lt_of_lt_of_le ?_ le_add_self
        simpa [h] using h2
    exact ⟨key _ (measurableSet_singleton 0) (Or.inl rfl),
      key _ measurableSet_Ioc (Or.inr (Or.inl ⟨hd0, le_rfl⟩)),
      key _ measurableSet_Ioc (Or.inr (Or.inr ⟨hvs.1, hvs.2.1.le⟩))⟩
  · have h := isTypedPValue_univP hd0 hd1 true n
    refine ⟨fun x => h.1 x 0, fun P hP v hv0 hv1 => ?_⟩
    simp_rw [← h.rejectProb_eq]
    exact h.2.2.2 P hP v hv0 hv1
  · have h := limit_sources hd0 hd1 true hq0 hq1 hH0 hH1 ha
    have h2 := h.1.sub (h.2 _ (between_monotoneNull hd0 hd1))
    rw [sub_zero] at h2
    refine h2.congr fun n => ?_
    simp_rw [← (isTypedPValue_univP hd0 hd1 true n).rejectProb_eq]
    exact sub_sub_sub_cancel_right _ _ _

/-- **The limiting value in all cases, and for restricted alternatives.** For every type of test, all
`0 < q < 1`, `0 ≤ H ≤ h(q)` and every level sequence, the best guaranteed power over `𝒜(q,H)` minus
`W_{n,s}(q,H)` tends to zero, for the risk-averse null and for the power-utility null. The critical
case is included, with the normal probability as `W_{n,s}`. If `H > 0`, the same holds when the
alternatives at horizon `n` are only the mixing Markov sources of order at most `n` with positive
transitions. -/
theorem best_power_limit (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) (q H α : ℝ) (c : ℝ≥0∞)
    (a : ℕ → ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q)
    (ha : Levels a α c) :
    Tendsto (fun n => bestPower det (monotoneNull d n) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      (0 < H →
        Tendsto (fun n => bestPower det (monotoneNull d n) (markovSources q H n) (a n) -
          limitValue det d q H α c a n) atTop (𝓝 0) ∧
        Tendsto (fun n => bestPower det (powerNull d n) (markovSources q H n) (a n) -
          limitValue det d q H α c a n) atTop (𝓝 0)) := by
  have h := (limit_sources hd0 hd1 det hq0 hq1 hH0 hH1 ha).2
  refine ⟨h _ (between_monotoneNull hd0 hd1), h _ (between_powerNull hd0 hd1), fun hH => ?_⟩
  have h2 := (limit_markovSources hd0 hd1 det hq0 hq1 hH hH1 ha).2
  exact ⟨h2 _ (between_monotoneNull hd0 hd1), h2 _ (between_powerNull hd0 hd1)⟩

/-- **At most three frequencies.** For `0 ≤ α < 1`, `0 < z ≤ 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`, the
minimum of `∫ f_s dν` over `ℱ(q,H)` is attained by a measure with masses `w₀` at `0`, `w₁` at some
`u₁ ∈ (0,z]` and `w₂` at some `u₂`, where `u₂ ∈ (z,1]` unless `w₂ = 0`. -/
theorem three_frequencies_suffice (det : Bool) (α z q H : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    ∃ w₀ w₁ w₂ u₁ u₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
      0 < u₁ ∧ u₁ ≤ z ∧ 0 ≤ u₂ ∧ u₂ ≤ 1 ∧ (w₂ = 0 ∨ z < u₂) ∧
      IsMinimizer det α z q H (pointMix w₀ w₁ w₂ 0 u₁ u₂) := by
  exact three_frequencies_suffice_proof det α z q H hα0 hα1 hz0 hz1 hq0 hq1 hH0 hH1

/-- **The critical case for independent moves.** Let `0 < d < q < 1`.

1. The sources in `𝒜(q,h(q))` are exactly the probability laws under which every prefix has the
   product law `B_{n,q}`.
2. If the levels have limit `α` and exponent `c = D(q‖d)`, then for each type of test and each of the
   two nulls, the best guaranteed power over `𝒜(q,h(q))` minus
   `Φ((n D(q‖d) + log α_n) / (√(n q (1 - q)) log(q (1 - d) / (d (1 - q)))))` tends to zero.
3. This guaranteed power can oscillate: some level sequence with exponent `D(q‖d)` and limit `0`
   gives it no limit, for either type of test and either null. -/
theorem critical_case (d q : ℝ) (hd0 : 0 < d) (hdq : d < q) (hq1 : q < 1) :
    (∀ μ : Measure (ℕ → Bool), μ ∈ sources q (Real.binEntropy q) ↔
      IsProbabilityMeasure μ ∧ ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) ∧
    (∀ (det : Bool) (α : ℝ) (a : ℕ → ℝ), Levels a α (ENNReal.ofReal (klBin q d)) →
      Tendsto (fun n => bestPower det (monotoneNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0)) ∧
    (∃ a : ℕ → ℝ, Levels a 0 (ENNReal.ofReal (klBin q d)) ∧ ∀ det : Bool,
      (¬ ∃ l : ℝ, Tendsto (fun n => bestPower det (monotoneNull d n)
        (sources q (Real.binEntropy q)) (a n)) atTop (𝓝 l)) ∧
      ¬ ∃ l : ℝ, Tendsto (fun n => bestPower det (powerNull d n)
        (sources q (Real.binEntropy q)) (a n)) atTop (𝓝 l)) := by
  have hq0 : 0 < q := hd0.trans hdq
  have hd1 : d < 1 := hdq.trans hq1
  have hH0 := Real.binEntropy_nonneg hq0.le hq1.le
  have hlim : ∀ (det : Bool) (α : ℝ) (a : ℕ → ℝ), Levels a α (ENNReal.ofReal (klBin q d)) →
      Tendsto (fun n => bestPower det (monotoneNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (sources q (Real.binEntropy q)) (a n) -
        criticalValue d q n (a n)) atTop (𝓝 0) := by
    intro det α a ha
    have h := (limit_sources hd0 hd1 det hq0 hq1 hH0 le_rfl ha).2
    have hV : ∀ n, limitValue det d q (Real.binEntropy q) α (ENNReal.ofReal (klBin q d)) a n =
        criticalValue d q n (a n) := fun n => by
      have hcr : Critical d q (Real.binEntropy q) (ENNReal.ofReal (klBin q d)) := ⟨rfl, hdq, rfl⟩
      rw [limitValue, ite_eq_left hcr]
    simp_rw [hV] at h
    exact ⟨h _ (between_monotoneNull hd0 hd1), h _ (between_powerNull hd0 hd1)⟩
  refine ⟨fun μ => ⟨fun hμ => ⟨hμ.1, prefixLaw_eq_iidMass hμ⟩, ?_⟩, hlim,
    oscLevel d q, levels_oscLevel hd0 hdq hq1, fun det => ?_⟩
  · rintro ⟨hP, hμ⟩
    rw [eq_iidSource_of_prefixLaw hq0.le hq1.le hμ]
    exact iidSource_mem_sources hq0.le hq1.le
  · have h := hlim det 0 _ (levels_oscLevel hd0 hdq hq1)
    exact ⟨not_tendsto_of_oscLevel hd0 hdq hq1 h.1, not_tendsto_of_oscLevel hd0 hdq hq1 h.2⟩

/-- **Simultaneous attainment and fixed-source rates.** Fix `0 < d < 1` and a type of test. One
sequence of p-values of that type is valid for the risk-averse null at every horizon and has all of
the following properties. It is chosen before `q`, `H`, the levels, the source and `r`.

1. For all `0 < q < 1`, `0 ≤ H ≤ h(q)` and every level sequence, its worst rejection probability over
   `𝒜(q,H)` at level `α_n` minus `W_{n,s}(q,H)` tends to zero. If `H > 0`, this also holds over the
   mixing Markov sources of order at most `n` with positive transitions.
2. For every source in `𝒜(q,H)` with `0 < q < 1`, almost surely over the history and one uniform draw
   used at all horizons, `-n⁻¹ log p_n` tends to `ℓ_d(q) - H`.
3. For every `r ≥ 0` for which `ℬ_r` is nonempty and every level sequence, its worst rejection
   probability over `ℬ_r` at level `α_n` tends to `G_s(p)`, where
   `p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. -/
theorem simultaneous_attainment (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) :
    ∃ p : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ, (∀ n, IsTypedPValue det (monotoneNull d n) (p n)) ∧
      (∀ (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
        H ≤ Real.binEntropy q → Levels a α c →
        Tendsto (fun n => worstPower (sources q H) (rejectProb (p n) (a n)) -
          limitValue det d q H α c a n) atTop (𝓝 0) ∧
        (0 < H → Tendsto (fun n => worstPower (markovSources q H n) (rejectProb (p n) (a n)) -
          limitValue det d q H α c a n) atTop (𝓝 0))) ∧
      (∀ (q H : ℝ) (μ : Measure (ℕ → Bool)), 0 < q → q < 1 → μ ∈ sources q H →
        ∀ᵐ s ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))),
          Tendsto (fun n => evidenceRate n (p n (firstMoves n s.1) s.2)) atTop
            (𝓝 ((surprisal d q - H : ℝ) : EReal))) ∧
      (∀ (r α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 ≤ r → (rateClass d r).Nonempty → Levels a α c →
        Tendsto (fun n => worstPower (rateClass d r) (rejectProb (p n) (a n))) atTop
          (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r)))) := by
  refine ⟨univP det d, isTypedPValue_univP hd0 hd1 det, fun q H α c a hq0 hq1 hH0 hH1 ha => ?_,
    fun q H μ hq0 hq1 hμ => ae_tendsto_evidenceRate hd0 hd1 det hq0 hq1 hμ,
    fun r α c a _ hne ha => (limit_rateClass hd0 hd1 det hne ha).1⟩
  exact ⟨(limit_sources hd0 hd1 det hq0 hq1 hH0 hH1 ha).1, fun hH =>
    (limit_markovSources hd0 hd1 det hq0 hq1 hH hH1 ha).1⟩

/-- **No valid sequence has a larger evidence rate.** Let `μ` be a source in `𝒜(q,H)` with
`0 < q < 1`, and let `v_n` be p-values of either type, valid for the power-utility null at every
horizon. The uniform draws `t_n` are independent of the history and may have any joint law `ρ` with
uniform marginals, for example one draw used at all horizons. Then almost surely
`limsup -n⁻¹ log v_n ≤ ℓ_d(q) - H`. -/
theorem evidence_rate_converse (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H)
    (v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ) (hv : ∀ n, IsTypedPValue false (powerNull d n) (v n))
    (ρ : Measure (ℕ → ℝ)) (hρ : IsProbabilityMeasure ρ)
    (hρu : ∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ s ∂(μ.prod ρ), limsup (fun n => evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
      ((surprisal d q - H : ℝ) : EReal) := by
  exact evidence_rate_converse_proof d hd0 hd1 q H hq0 hq1 μ hμ v hv ρ hρ hρu

/-- **When the evidence rate is zero.** For a source in `𝒜(q,H)` with `0 < q < 1`, the rate
`ℓ_d(q) - H` is nonnegative. It is zero exactly when `q ≤ d` and every prefix has the product law
`B_{n,q}`. -/
theorem evidence_rate_eq_zero_iff (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H) :
    0 ≤ surprisal d q - H ∧
      (surprisal d q - H = 0 ↔
        q ≤ d ∧ ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) := by
  exact evidence_rate_eq_zero_iff_proof d hd0 hd1 q H hq0 hq1 μ hμ

/-! ## Explicit consequences -/

/-- **Randomized tests at a positive limiting level.** Let `0 < d < 1` and `0 < α < 1`. Every level
sequence with limit `α` has cutoff `d`. For `0 < q < 1` and `0 ≤ H ≤ h(q)` the randomized value is
`α` if `q ≤ d`. If `q > d` it is `α + (1 - α) w`, where `w` is the smallest number in
`[(q - d)/(1 - d), 1]` with `(1 - w) h(d) + w h(d + (q - d)/w) ≥ H`. -/
theorem positive_level_randomized (d α : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
    (hα1 : α < 1) :
    (∀ (a : ℕ → ℝ) (c : ℝ≥0∞), Levels a α c → cutoff d c = d) ∧
      ∀ q H : ℝ, 0 < q → q < 1 → 0 ≤ H → H ≤ Real.binEntropy q →
        (q ≤ d → mixValue false α d q H = α) ∧
        (d < q → ∃ w, IsLeast (weightSet d q H) w ∧
          mixValue false α d q H = α + (1 - α) * w) := by
  exact positive_level_randomized_proof d α hd0 hd1 hα0 hα1

/-- **The threshold function.** For `0 < d < 1` and `d ≤ v < 1`,
`τ(v) = d + (h(d) + d log v) / (-log(1 - v))`. On `[d,1)` the function `τ` is continuous and strictly
decreasing, with `τ(d) = 1` and limit `d` at `1`. For every `α ∈ (d,1)` the equation `τ(v) = α` has
exactly one solution in `(d,1)`. -/
theorem threshold_function (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ v, d ≤ v → v < 1 →
      tau d v = d + (Real.binEntropy d + d * Real.log v) / -Real.log (1 - v)) ∧
    ContinuousOn (tau d) (Set.Ico d 1) ∧ StrictAntiOn (tau d) (Set.Ico d 1) ∧ tau d d = 1 ∧
    Tendsto (tau d) (𝓝[<] 1) (𝓝 d) ∧
    ∀ α, d < α → α < 1 → ∃! v, d < v ∧ v < 1 ∧ tau d v = α := by
  exact threshold_function_proof d hd0 hd1

/-- **A minimizing mixture for deterministic tests at a positive limiting level.** Let `0 < d < 1`,
`0 < α < 1`, `0 < q < 1`, `0 ≤ H ≤ h(q)` and let `v_*` be the point `vs` of `IsTopPoint d α`. Write
`P(u) = (u, h(u))`, `Q = (q,H)` and let `T` be the closed triangle with vertices `P(0)`, `P(d)`,
`P(v_*)`.

1. If `α > d` and `H ≤ q h(v_*)/v_*`, there is exactly one `v ∈ [max(q,v_*), 1]` with
   `q h(v)/v = H`, and the masses `1 - q/v` at `0` and `q/v` at `v` give a minimizer.
2. If `Q ∈ T` and `α > d`, there is exactly one choice of nonnegative weights with sum one that
   expresses `Q` through the three vertices, and these weights at `0`, `d`, `v_*` give a minimizer.
   If `Q ∈ T` and `α ≤ d`, a minimizer has mean `q` and is supported on `{0,d}` when `q ≤ d`, and on
   `{d,1}` when `q > d`.
3. If neither case applies and `q < d`, there is exactly one `u ∈ [q,d)` with `q h(u)/u = H`, and the
   masses `1 - q/u` at `0` and `q/u` at `u` give a minimizer.
4. If neither case applies and `q > d`, there is exactly one `v ∈ [q,v_*)` with
   `h(d) + (q - d)(h(v) - h(d))/(v - d) = H`, and the masses `(v - q)/(v - d)` at `d` and
   `(q - d)/(v - d)` at `v` give a minimizer.

If neither of the first two cases applies, then `q ≠ d`, so the four cases exhaust the domain. -/
theorem deterministic_rule (d α q H vs : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hα0 : 0 < α)
    (hα1 : α < 1) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q)
    (hvs : IsTopPoint d α vs) :
    (d < α → H ≤ q * Real.binEntropy vs / vs →
      (∃! v, max q vs ≤ v ∧ v ≤ 1 ∧ q * Real.binEntropy v / v = H) ∧
        ∀ v, max q vs ≤ v → v ≤ 1 → q * Real.binEntropy v / v = H →
          IsMinimizer true α d q H (pointMix (1 - q / v) (q / v) 0 0 v 0)) ∧
    ((q, H) ∈ entropyTriangle d vs →
      (d < α → ∃! w : ℝ × ℝ × ℝ, 0 ≤ w.1 ∧ 0 ≤ w.2.1 ∧ 0 ≤ w.2.2 ∧ w.1 + w.2.1 + w.2.2 = 1 ∧
        w.2.1 * d + w.2.2 * vs = q ∧
        w.2.1 * Real.binEntropy d + w.2.2 * Real.binEntropy vs = H) ∧
      (d < α → ∀ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
        w₁ * d + w₂ * vs = q → w₁ * Real.binEntropy d + w₂ * Real.binEntropy vs = H →
        IsMinimizer true α d q H (pointMix w₀ w₁ w₂ 0 d vs)) ∧
      (α ≤ d → q ≤ d → IsMinimizer true α d q H (pointMix (1 - q / d) (q / d) 0 0 d 0)) ∧
      (α ≤ d → d < q →
        IsMinimizer true α d q H
          (pointMix ((1 - q) / (1 - d)) ((q - d) / (1 - d)) 0 d 1 0))) ∧
    (¬ (d < α ∧ H ≤ q * Real.binEntropy vs / vs) → (q, H) ∉ entropyTriangle d vs →
      q ≠ d ∧
      (q < d → (∃! u, q ≤ u ∧ u < d ∧ q * Real.binEntropy u / u = H) ∧
        ∀ u, q ≤ u → u < d → q * Real.binEntropy u / u = H →
          IsMinimizer true α d q H (pointMix (1 - q / u) (q / u) 0 0 u 0)) ∧
      (d < q →
        (∃! v, q ≤ v ∧ v < vs ∧ Real.binEntropy d +
          (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H) ∧
        ∀ v, q ≤ v → v < vs → Real.binEntropy d +
            (q - d) * ((Real.binEntropy v - Real.binEntropy d) / (v - d)) = H →
          IsMinimizer true α d q H
            (pointMix ((v - q) / (v - d)) ((q - d) / (v - d)) 0 d v 0))) := by
  exact deterministic_rule_proof d α q H vs hd0 hd1 hα0 hα1 hq0 hq1 hH0 hH1 hvs

/-- **Three frequencies are necessary.** Let `0 < d < α < 1` and let `v_* ∈ (d,1)` solve
`τ(v_*) = α`. The open triangle with vertices `P(0)`, `P(d)`, `P(v_*)` is not empty. Each of its
points `(q,H)` has `0 < q < 1` and `0 ≤ H ≤ h(q)`, and for it exactly one probability measure in
`ℱ(q,H)` minimizes the deterministic cost. That measure has positive mass at each of `0`, `d` and
`v_*`, and no other mass. -/
theorem three_frequencies_necessary (d α vs : ℝ) (hd0 : 0 < d) (hdα : d < α) (hα1 : α < 1)
    (hvs : IsTopPoint d α vs) :
    (interior (entropyTriangle d vs)).Nonempty ∧
      ∀ q H : ℝ, (q, H) ∈ interior (entropyTriangle d vs) →
        0 < q ∧ q < 1 ∧ 0 ≤ H ∧ H ≤ Real.binEntropy q ∧
        ∃ w₀ w₁ w₂ : ℝ, 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          ∀ ν : Measure ℝ, IsMinimizer true α d q H ν ↔ ν = pointMix w₀ w₁ w₂ 0 d vs := by
  exact three_frequencies_necessary_proof d α vs hd0 hdα hα1 hvs

/-- **Vanishing levels.** Let `0 < z ≤ 1`, `0 < q < 1` and `0 ≤ H ≤ h(q)`. With `α = 0`, for both
types of test, the minimum over `ℱ(q,H)` is `0` if `q ≤ z`. If `q > z` it is the smallest number `w`
in `[(q - z)/(1 - z), 1]` with `(1 - w) h(z) + w h(z + (q - z)/w) ≥ H`. -/
theorem vanishing_level (det : Bool) (z q H : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) :
    (q ≤ z → mixValue det 0 z q H = 0) ∧
      (z < q → IsLeast (weightSet z q H) (mixValue det 0 z q H)) := by
  exact vanishing_level_proof det z q H hz0 hz1 hq0 hq1 hH0 hH1

/-- **Classes defined by an evidence rate.** Let `r ≥ 0` with `ℬ_r` nonempty and let
`p = inf {q ∈ (0,1) : ℓ_d(q) ≥ r}`. For every level sequence, each type of test and each of the two
nulls, the best guaranteed power over `ℬ_r` tends to `G_s(p)`. -/
theorem rate_class_power (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (det : Bool) (r α : ℝ) (c : ℝ≥0∞)
    (a : ℕ → ℝ) (hr : 0 ≤ r) (hne : (rateClass d r).Nonempty) (ha : Levels a α c) :
    Tendsto (fun n => bestPower det (monotoneNull d n) (rateClass d r) (a n)) atTop
        (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) ∧
      Tendsto (fun n => bestPower det (powerNull d n) (rateClass d r) (a n)) atTop
        (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) := by
  have h := (limit_rateClass hd0 hd1 det hne ha).2
  exact ⟨h _ (between_monotoneNull hd0 hd1), h _ (between_powerNull hd0 hd1)⟩

/-- **An example.** For `d = 1/4`, `q = 1/2` and levels `1/(n + 1)`, the best guaranteed power tends,
for each type of test and each of the two nulls, to `1/3` at entropy rate `0` and to `1/2` at entropy
rate `h(1/4)`. -/
theorem quarter_half_example (det : Bool) :
    (Tendsto (fun n : ℕ => bestPower det (monotoneNull (1 / 4) n) (sources (1 / 2) 0)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 3)) ∧
      Tendsto (fun n : ℕ => bestPower det (powerNull (1 / 4) n) (sources (1 / 2) 0)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 3))) ∧
    Tendsto (fun n : ℕ => bestPower det (monotoneNull (1 / 4) n)
        (sources (1 / 2) (Real.binEntropy (1 / 4))) (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) ∧
      Tendsto (fun n : ℕ => bestPower det (powerNull (1 / 4) n)
        (sources (1 / 2) (Real.binEntropy (1 / 4))) (1 / ((n : ℝ) + 1))) atTop (𝓝 (1 / 2)) := by
  have h2 : Real.binEntropy (1 / 4) ≤ Real.binEntropy (1 / 2) := by
    have e : Real.binEntropy (1 / 2) = Real.log 2 := by
      rw [one_div]; exact Real.binEntropy_two_inv
    rw [e]; exact Real.binEntropy_le_log_two
  have h0 := Real.binEntropy_nonneg (p := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨quarter_limit det le_rfl (h0.trans h2) (mixValue_quarter_half_zero det),
    quarter_limit det h0 h2 (mixValue_quarter_half det)⟩

/-! ## Finite observations and possible frequency limits -/

/-- **The exact set of finite windows.** Let `0 < q < 1`, `0 ≤ H ≤ h(q)`, and consider words of length
`n + 1`.

1. The prefix laws of the sources in `𝒜(q,H)` are exactly the probability laws `P` on these words
   that are balanced, have a strongly connected graph, give the first move mean `q`, and satisfy
   `J(P) ≥ H`.
2. The closure of this set of laws drops only the connectivity condition. On a finite set,
   coordinatewise convergence is convergence in total variation.
3. If `H > 0`, every law in 1 is the prefix law of a source in `𝒜(q,H)` that is Markov of some finite
   order.
4. If `H > 0`, every strictly positive exchangeable probability law `P` on these words with first mean
   `q` and `J(P) ≥ H` is the prefix law of a mixing Markov source in `𝒜(q,H)` of order at most
   `n + 1` with positive transitions. -/
theorem finite_windows (n : ℕ) (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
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
  exact finite_windows_proof n q H hq0 hq1 hH0 hH1

/-- **The possible limits of the observed down fraction.** Let `0 < q < 1` and `0 ≤ H ≤ h(q)`. The
sources may change with the horizon.

1. If sources `A j ∈ 𝒜(q,H)` are observed at strictly increasing horizons `k j` and the laws of
   `U_{k j}` converge weakly to a probability measure `ν`, then `ν ∈ ℱ(q,H)`.
2. Every `ν ∈ ℱ(q,H)` is the weak limit of the laws of `U_n`, along all `n`, for some sources
   `A n ∈ 𝒜(q,H)`. If `H > 0`, these can be chosen mixing and Markov of order at most `n` with
   positive transitions for every `n ≥ 1`. -/
theorem frequency_limits (q H : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H)
    (hH1 : H ≤ Real.binEntropy q) :
    (∀ (A : ℕ → Measure (ℕ → Bool)) (k : ℕ → ℕ) (ν : Measure ℝ), StrictMono k →
      (∀ j, A j ∈ sources q H) → IsProbabilityMeasure ν →
      (∀ f : ℝ →ᵇ ℝ, Tendsto (fun j => ∫ w, f (downFraction (k j) w) ∂(A j)) atTop
        (𝓝 (∫ u, f u ∂ν))) → Feasible q H ν) ∧
    ∀ ν, Feasible q H ν → ∃ A : ℕ → Measure (ℕ → Bool), (∀ n, A n ∈ sources q H) ∧
      (0 < H → ∀ n, 1 ≤ n → A n ∈ markovSources q H n) ∧
      ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n => ∫ w, f (downFraction n w) ∂(A n)) atTop
        (𝓝 (∫ u, f u ∂ν)) := by
  exact frequency_limits_proof q H hq0 hq1 hH0 hH1

/-- **A source can hide its rate at any one horizon.** Let `0 < d < 1`, `0 < q < 1` and
`0 ≤ H ≤ h(q)`. At every horizon `n` some source in `𝒜(q,H)` has exactly the product prefix law
`B_{n,q}`. If moreover `q ≤ d` and `H < h(q)`, then the rate `ℓ_d(q) - H` is positive, and yet at
every horizon and every level `a ∈ (0,1)` the best guaranteed power over `𝒜(q,H)` is at most `a`, for
each type of test and each of the two nulls. -/
theorem hidden_rate (d q H : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) :
    (∀ n : ℕ, ∃ μ ∈ sources q H, ∀ x : Fin n → Bool, prefixLaw μ n x = iidMass q x) ∧
      (q ≤ d → H < Real.binEntropy q → 0 < surprisal d q - H ∧
        ∀ (n : ℕ) (det : Bool) (a : ℝ), 0 < a → a < 1 →
          bestPower det (monotoneNull d n) (sources q H) a ≤ a ∧
            bestPower det (powerNull d n) (sources q H) a ≤ a) := by
  refine ⟨sources_nonempty hq0 hq1 hH0 hH1, fun hqd hH => ⟨?_, fun n det a ha0 _ => ⟨?_, ?_⟩⟩⟩
  · rw [surprisal_of_le hqd]; linarith
  · exact hidden_rate_aux hd0 hd1 hq0 hq1 hH0 hH1 hqd det ha0.le
      (powerNull_subset_monotoneNull hd0 hd1)
  · exact hidden_rate_aux hd0 hd1 hq0 hq1 hH0 hH1 hqd det ha0.le subset_rfl

/-! ## Likelihood comparison and the longer horizon -/

/-- **The likelihood cost of the risk-averse null.** For `0 < d < 1` the function
`√(2π u (1 - u)) (1 - u (1 - d) / ((1 - u) d))` attains its maximum `κ(d) > 0` over `0 < u < d`. The
maximum over words of length `n` of the ratio of the likelihood suprema over the risk-averse and the
power-utility null, divided by `√n`, tends to `κ(d)`. Its logarithm minus `(log n)/2` tends to
`log κ(d)`. -/
theorem likelihood_cost (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∃ u ∈ Set.Ioo 0 d, kappaFun d u = kappa d ∧ ∀ u' ∈ Set.Ioo 0 d, kappaFun d u' ≤ kappaFun d u) ∧
      0 < kappa d ∧
      Tendsto (fun n : ℕ => likelihoodPrice d (monotoneNull d n) / √n) atTop (𝓝 (kappa d)) ∧
      Tendsto (fun n : ℕ => Real.log (likelihoodPrice d (monotoneNull d n)) - Real.log n / 2) atTop
        (𝓝 (Real.log (kappa d))) := by
  exact likelihood_cost_proof d hd0 hd1

/-- **A longer efficiency horizon leaves the limits unchanged.** Let `0 < d < 1` and let the null at
horizon `n` be the restriction to the first `n` moves of the risk-averse null at horizon `n + m n`,
for any choice of `m n ≥ 0`.

1. This null contains the power-utility null and is contained in the risk-averse null. So every
   p-value valid for the risk-averse null is valid for it.
2. The best guaranteed power over `𝒜(q,H)` minus `W_{n,s}(q,H)` tends to zero. The same holds over the
   restricted Markov alternatives if `H > 0`.
3. The best guaranteed power over a nonempty class `ℬ_r` with `r ≥ 0` has the same limit `G_s(p)`.
4. For p-values valid for this null, almost surely the limit superior of `-n⁻¹ log v_n` is at most
   `ℓ_d(q) - H`, where the uniform draws are as in `evidence_rate_converse`. -/
theorem longer_horizon_limits (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (m : ℕ → ℕ) :
    (∀ n, powerNull d n ⊆ longNull d n (m n) ∧ longNull d n (m n) ⊆ monotoneNull d n) ∧
    (∀ (det : Bool) (n : ℕ) (p : (Fin n → Bool) → ℝ → ℝ),
      IsTypedPValue det (monotoneNull d n) p → IsTypedPValue det (longNull d n (m n)) p) ∧
    (∀ (det : Bool) (q H α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 < q → q < 1 → 0 ≤ H →
      H ≤ Real.binEntropy q → Levels a α c →
      Tendsto (fun n => bestPower det (longNull d n (m n)) (sources q H) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      (0 < H → Tendsto (fun n => bestPower det (longNull d n (m n)) (markovSources q H n) (a n) -
        limitValue det d q H α c a n) atTop (𝓝 0))) ∧
    (∀ (det : Bool) (r α : ℝ) (c : ℝ≥0∞) (a : ℕ → ℝ), 0 ≤ r → (rateClass d r).Nonempty →
      Levels a α c → Tendsto (fun n => bestPower det (longNull d n (m n)) (rateClass d r) (a n))
        atTop (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r)))) ∧
    ∀ (q H : ℝ) (μ : Measure (ℕ → Bool)) (v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ)
      (ρ : Measure (ℕ → ℝ)), 0 < q → q < 1 → μ ∈ sources q H →
      (∀ n, IsTypedPValue false (longNull d n (m n)) (v n)) → IsProbabilityMeasure ρ →
      (∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) →
      ∀ᵐ s ∂(μ.prod ρ), limsup (fun n => evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
        ((surprisal d q - H : ℝ) : EReal) := by
  have hN : ∀ n, powerNull d n ⊆ longNull d n (m n) ∧ longNull d n (m n) ⊆ monotoneNull d n :=
    fun n => ⟨powerNull_subset_longNull hd0 hd1 (m n), longNull_subset_monotoneNull hd0 hd1 (m n)⟩
  refine ⟨hN, fun det n p hp => hp.anti (hN n).2, fun det q H α c a hq0 hq1 hH0 hH1 ha =>
    ⟨(limit_sources hd0 hd1 det hq0 hq1 hH0 hH1 ha).2 _ hN, fun hH =>
      (limit_markovSources hd0 hd1 det hq0 hq1 hH hH1 ha).2 _ hN⟩,
    fun det r α c a _ hne ha => (limit_rateClass hd0 hd1 det hne ha).2 _ hN,
    fun q H μ v ρ hq0 hq1 hμ hv hρ hρu => ?_⟩
  exact evidence_rate_converse_proof d hd0 hd1 q H hq0 hq1 μ hμ v (fun n => (hv n).anti (hN n).1)
    ρ hρ hρu

/-- **An exchangeable prefix bound.** Let `m ≥ 1` and let `P` be an exchangeable probability law on
words of length `n + m`. The probability under `P` that the first `n` moves form the word `x` is at
most `√(π/e) √((n + m)/m) B_{n,K(x)/n}(x)`. -/
theorem exchangeable_prefix_bound (n m : ℕ) (hm : 1 ≤ m) (P : (Fin (n + m) → Bool) → ℝ)
    (hP : IsWordLaw P) (hex : IsExchangeable P) (x : Fin n → Bool) :
    prefixMarginal m P x ≤ √(Real.pi / Real.exp 1) * √(((n : ℝ) + m) / m) *
      iidMass ((downCount x : ℝ) / n) x := by
  exact exchangeable_prefix_bound_proof n m hm P hP hex x

/-- **The likelihood price of a longer horizon.** Let `0 < d < 1` and let the null be the restriction
to the first `n` moves of the risk-averse null at horizon `n + m`.

1. For every word with down count at least `n d`, the ratio of its likelihood supremum over this null
   to that over the power-utility null is at most `2`.
2. If `m ≥ 1`, the maximum `Λ(n,m)` of this ratio over all words is at most
   `max(2, √(π (n + m)/(e m)))`.
3. Along any `n_j ≥ 1` and `m_j → ∞` with `m_j / n_j → 0`, `Λ(n_j, m_j) / √(n_j / m_j)` tends to
   `√(π/e)`. -/
theorem longer_horizon_likelihood (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ (n m : ℕ) (x : Fin n → Bool), (n : ℝ) * d ≤ downCount x →
      supLikelihood (longNull d n m) x / supLikelihood (powerNull d n) x ≤ 2) ∧
    (∀ n m : ℕ, 1 ≤ m → likelihoodPrice d (longNull d n m) ≤
      max 2 √(Real.pi * ((n : ℝ) + m) / (Real.exp 1 * m))) ∧
    ∀ n m : ℕ → ℕ, (∀ j, 1 ≤ n j) → Tendsto m atTop atTop →
      Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 0) →
      Tendsto (fun j => likelihoodPrice d (longNull d (n j) (m j)) / √((n j : ℝ) / m j)) atTop
        (𝓝 √(Real.pi / Real.exp 1)) := by
  exact longer_horizon_likelihood_proof d hd0 hd1

/-! ## The market behind the two nulls -/

/-- **The up-and-down market.** For an up factor `a > 1` and a down factor `0 < b < 1` with zero
interest, `d = (a - 1)/(a - b)` lies in `(0,1)` and is the risk-neutral down probability. The
power-utility tilts `g(k) = (b/a) ^ (γ k)` with `γ ≥ 0` give exactly the product laws `B_{n,u}` with
`0 < u ≤ d`, and all of these belong to the risk-averse null. Every `d ∈ (0,1)` comes from such a
market. -/
theorem market_model :
    (∀ a b : ℝ, 1 < a → 0 < b → b < 1 →
      0 < (a - 1) / (a - b) ∧ (a - 1) / (a - b) < 1 ∧
      (a - 1) / (a - b) * b + (1 - (a - 1) / (a - b)) * a = 1 ∧
      ∀ n : ℕ, powerNull ((a - 1) / (a - b)) n =
          {P | ∃ γ : ℝ, 0 ≤ γ ∧
            ∀ x, P x = tiltLaw ((a - 1) / (a - b)) (fun k => (b / a) ^ (γ * k)) x} ∧
        powerNull ((a - 1) / (a - b)) n ⊆ monotoneNull ((a - 1) / (a - b)) n) ∧
    ∀ d : ℝ, 0 < d → d < 1 → ∃ a b : ℝ, 1 < a ∧ 0 < b ∧ b < 1 ∧ d = (a - 1) / (a - b) := by
  exact market_model_proof

end

end OnePriceHistoryVersusEveryRisk
