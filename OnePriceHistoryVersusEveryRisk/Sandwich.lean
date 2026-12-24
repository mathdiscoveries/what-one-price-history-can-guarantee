/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.UpperMix
public import OnePriceHistoryVersusEveryRisk.Critical
public import OnePriceHistoryVersusEveryRisk.Frequency
public import OnePriceHistoryVersusEveryRisk.Rates

/-!
# From two-sided bounds to the limits of guaranteed power

A lower bound for one p-value that is valid for the risk-averse null and an upper bound for all tests
of the power-utility null determine the best guaranteed power for every null between the two.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ} {n : ℕ} {det : Bool}

/-! ### Tests, worst power and best power -/

lemma IsTest.anti {N N' : Set ((Fin n → Bool) → ℝ)} {a : ℝ} {φ : (Fin n → Bool) → ℝ}
    (h : IsTest det N a φ) (hN : N' ⊆ N) : IsTest det N' a φ :=
  ⟨h.1, h.2.1, fun P hP => h.2.2 P (hN hP)⟩

/-- A p-value gives a test at every level `a ∈ [0,1]`. -/
lemma IsTypedPValue.isTest {N : Set ((Fin n → Bool) → ℝ)} {p : (Fin n → Bool) → ℝ → ℝ}
    (hp : IsTypedPValue det N p) {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    IsTest det N a (rejectProb p a) := by
  refine ⟨fun x => ⟨rejectProb_nonneg p a x, rejectProb_le_one p a x⟩, fun hd x => ?_,
    fun P hP => hp.2.2.2 P hP a h0 h1⟩
  by_cases h : p x 0 ≤ a
  · right
    exact rejectProb_eq_one fun t => (hp.2.2.1 hd x t 0).trans_le h
  · left
    have : {t | p x t ≤ a} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [hp.2.2.1 hd x t 0]
    simp [rejectProb, this]

lemma power_nonneg (μ : Measure (ℕ → Bool)) {φ : (Fin n → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x) :
    0 ≤ ∑ x, prefixLaw μ n x * φ x :=
  Finset.sum_nonneg fun x _ => mul_nonneg (prefixLaw_nonneg μ n x) (hφ x)

lemma power_le_one (μ : Measure (ℕ → Bool)) [IsProbabilityMeasure μ] {φ : (Fin n → Bool) → ℝ}
    (hφ : ∀ x, φ x ≤ 1) : ∑ x, prefixLaw μ n x * φ x ≤ 1 := by
  rw [← sum_prefixLaw (μ := μ) n]
  exact Finset.sum_le_sum fun x _ =>
    (mul_le_mul_of_nonneg_left (hφ x) (prefixLaw_nonneg μ n x)).trans_eq (mul_one _)

variable {𝓑 : Set (Measure (ℕ → Bool))}

lemma worstPower_le {φ : (Fin n → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x) {μ : Measure (ℕ → Bool)}
    (hμ : μ ∈ 𝓑) : worstPower 𝓑 φ ≤ ∑ x, prefixLaw μ n x * φ x :=
  csInf_le ⟨0, by rintro r ⟨ν, _, rfl⟩; exact power_nonneg ν hφ⟩ ⟨μ, hμ, rfl⟩

lemma le_worstPower {φ : (Fin n → Bool) → ℝ} (hne : 𝓑.Nonempty) {b : ℝ}
    (h : ∀ μ ∈ 𝓑, b ≤ ∑ x, prefixLaw μ n x * φ x) : b ≤ worstPower 𝓑 φ := by
  obtain ⟨μ, hμ⟩ := hne
  exact le_csInf ⟨_, μ, hμ, rfl⟩ (by rintro r ⟨ν, hν, rfl⟩; exact h ν hν)

lemma worstPower_anti {φ : (Fin n → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x) {𝓒 : Set (Measure (ℕ → Bool))}
    (hne : 𝓒.Nonempty) (h : 𝓒 ⊆ 𝓑) : worstPower 𝓑 φ ≤ worstPower 𝓒 φ :=
  le_worstPower hne fun _ hμ => worstPower_le hφ (h hμ)

lemma worstPower_le_bestPower {N : Set ((Fin n → Bool) → ℝ)} {a : ℝ} {φ : (Fin n → Bool) → ℝ}
    (hne : 𝓑.Nonempty) (hB : ∀ μ ∈ 𝓑, IsProbabilityMeasure μ) (hφ : IsTest det N a φ) :
    worstPower 𝓑 φ ≤ bestPower det N 𝓑 a := by
  obtain ⟨μ, hμ⟩ := hne
  have := hB μ hμ
  refine le_csSup ⟨1, ?_⟩ ⟨φ, hφ, rfl⟩
  rintro r ⟨ψ, hψ, rfl⟩
  exact (worstPower_le (fun x => (hψ.1 x).1) hμ).trans (power_le_one μ fun x => (hψ.1 x).2)

lemma bestPower_le {N : Set ((Fin n → Bool) → ℝ)} {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ φ, IsTest det N a φ → worstPower 𝓑 φ ≤ b) : bestPower det N 𝓑 a ≤ b := by
  refine csSup_le ⟨_, fun _ => 0, ⟨by simp, by simp, by simpa using fun _ _ => ha⟩, rfl⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  exact h φ hφ

/-! ### The combined p-value with the universal code -/

/-- The p-value sequence of all attainment results: the combined p-value with the universal code. -/
def univP (det : Bool) (d : ℝ) (n : ℕ) : (Fin n → Bool) → ℝ → ℝ := comboP det d codeMass

lemma isTypedPValue_univP (h0 : 0 < d) (h1 : d < 1) (det : Bool) (n : ℕ) :
    IsTypedPValue det (monotoneNull d n) (univP det d n) :=
  isTypedPValue_comboP h0 h1 det _ codeMass_pos (sum_codeMass n)

/-- **The sandwich.** Suppose that, up to errors that tend to zero, all tests of level `a n` for the
power-utility null have worst power at most `V n` over `𝓑 n`, and that the p-value `univP` rejects at
level `a n` with probability at least `V n` under every law in `𝓑 n`. Then the worst power of `univP`
minus `V n` tends to zero, and so does the best guaranteed power minus `V n` for every null between
the power-utility and the risk-averse null. -/
theorem sandwich (h0 : 0 < d) (h1 : d < 1) (det : Bool) {a : ℕ → ℝ} {𝓑 : ℕ → Set (Measure (ℕ → Bool))}
    {V : ℕ → ℝ} (ha : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 1) (hne : ∀ᶠ n in atTop, (𝓑 n).Nonempty)
    (hB : ∀ n, ∀ μ ∈ 𝓑 n, IsProbabilityMeasure μ)
    (hup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ φ : (Fin n → Bool) → ℝ,
      IsTest det (powerNull d n) (a n) φ → worstPower (𝓑 n) φ ≤ V n + ε)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ μ ∈ 𝓑 n,
      V n - ε ≤ ∑ x, prefixLaw μ n x * rejectProb (univP det d n) (a n) x) :
    Tendsto (fun n => worstPower (𝓑 n) (rejectProb (univP det d n) (a n)) - V n) atTop (𝓝 0) ∧
      ∀ N : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ),
        (∀ n, powerNull d n ⊆ N n ∧ N n ⊆ monotoneNull d n) →
        Tendsto (fun n => bestPower det (N n) (𝓑 n) (a n) - V n) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      V n - ε ≤ worstPower (𝓑 n) (rejectProb (univP det d n) (a n)) ∧
      ∀ N : Set ((Fin n → Bool) → ℝ), powerNull d n ⊆ N → N ⊆ monotoneNull d n →
        worstPower (𝓑 n) (rejectProb (univP det d n) (a n)) ≤ bestPower det N (𝓑 n) (a n) ∧
        bestPower det N (𝓑 n) (a n) ≤ V n + ε := by
    intro ε hε
    filter_upwards [ha, hne, hup ε hε, hlo ε hε] with n han hnen hupn hlon
    refine ⟨le_worstPower hnen hlon, fun N hN1 hN2 => ⟨?_, ?_⟩⟩
    · exact worstPower_le_bestPower hnen (hB n)
        (((isTypedPValue_univP h0 h1 det n).isTest han.1 han.2).anti hN2)
    · exact bestPower_le han.1 fun φ hφ => hupn φ (hφ.anti hN1)
  constructor
  · rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (half_pos hε)] with n hn
    have h2 := hn.2 _ (powerNull_subset_monotoneNull h0 h1) subset_rfl
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hn.1, h2.1, h2.2]
  · intro N hN
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [key (ε / 2) (half_pos hε)] with n hn
    have h2 := hn.2 _ (hN n).1 (hN n).2
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith [hn.1, h2.1, h2.2]

lemma Levels.eventually_mem {a : ℕ → ℝ} {α : ℝ} {c : ℝ≥0∞} (ha : Levels a α c) :
    ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ 1 := by
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact ⟨(ha.1 n hn).1.le, (ha.1 n hn).2.le⟩

lemma isTest_powerNull_level (h0 : 0 < d) {a : ℝ} {φ : (Fin n → Bool) → ℝ}
    (h : IsTest det (powerNull d n) a φ) : iidPower d φ ≤ a :=
  h.2.2 _ ⟨d, h0, le_rfl, fun _ => rfl⟩

/-! ### Fixed down frequency and entropy rate -/

/-- **Limits over subclasses of `𝒜(q,H)`.** Let `𝓑 n ⊆ 𝒜(q,H)` be nonempty for large `n`, and let the
worst power over `𝓑 n` be at most the power under every admissible mixture of product laws, for all
large `n`. Then `univP` attains the value `W_{n,s}(q,H)` up to `o(1)`, and this is the best guaranteed
power for every null between the power-utility and the risk-averse null. -/
theorem limit_of_subclass (h0 : 0 < d) (h1 : d < 1) (det : Bool) {q H α : ℝ} {c : ℝ≥0∞} {a : ℕ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) (ha : Levels a α c)
    {𝓑 : ℕ → Set (Measure (ℕ → Bool))} (hsub : ∀ n, 𝓑 n ⊆ sources q H)
    (hne : ∀ᶠ n in atTop, (𝓑 n).Nonempty)
    (hmix : ∀ᶠ n in atTop, ∀ ν, Feasible q H ν → ∀ φ : (Fin n → Bool) → ℝ,
      (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) → worstPower (𝓑 n) φ ≤ ∫ u, iidPower u φ ∂ν) :
    Tendsto (fun n => worstPower (𝓑 n) (rejectProb (univP det d n) (a n)) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      ∀ N : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ),
        (∀ n, powerNull d n ⊆ N n ∧ N n ⊆ monotoneNull d n) →
        Tendsto (fun n => bestPower det (N n) (𝓑 n) (a n) - limitValue det d q H α c a n)
          atTop (𝓝 0) := by
  have hprob : ∀ n, ∀ μ ∈ 𝓑 n, IsProbabilityMeasure μ := fun n μ hμ => (hsub n hμ).1
  by_cases hcr : Critical d q H c
  · obtain ⟨rfl, hdq, -⟩ := id hcr
    have hV : ∀ n, limitValue det d q (Real.binEntropy q) α c a n = criticalValue d q n (a n) :=
      fun n => by rw [limitValue, ite_eq_left hcr]
    refine sandwich h0 h1 det ha.eventually_mem hne hprob (fun ε hε => ?_) fun ε hε => ?_
    · filter_upwards [eventually_iidPower_le_criticalValue h0 hdq hq1 hε, hmix,
        eventually_ge_atTop 1] with n hn hmixn hn1 φ hφ
      rw [hV]
      refine (hmixn _ (feasible_dirac hq0.le hq1.le le_rfl) φ hφ.1).trans ?_
      rw [integral_dirac]
      exact hn (a n) φ (ha.1 n hn1).1 hφ.1 (isTest_powerNull_level h0 hφ)
    · filter_upwards [eventually_criticalValue_le h0 hdq hq1 det hε, eventually_ge_atTop 1]
        with n hn hn1 μ hμ
      rw [hV]
      have h2 := hn (a n) codeMass (ha.1 n hn1).1
      refine h2.trans_eq (Finset.sum_congr rfl fun x _ => ?_)
      rw [prefixLaw_eq_iidMass (hsub n hμ)]; rfl
  · have hV : ∀ n, limitValue det d q H α c a n = mixValue det α (cutoff d c) q H :=
      fun n => by rw [limitValue, ite_eq_right hcr]
    refine sandwich h0 h1 det ha.eventually_mem hne hprob (fun ε hε => ?_) fun ε hε => ?_
    · obtain ⟨ν, hν, hev⟩ := exists_feasible_power_le h0 h1 ha det hq0 hq1 hH0 hH1 hcr hε
      filter_upwards [hev, hmix] with n hn hmixn φ hφ
      rw [hV]
      exact (hmixn ν hν φ hφ.1).trans (hn φ hφ)
    · have := eventually_forall_power_ge h0 h1 det ha (fun n => codeMass) 𝓑
        (fun n μ hμ => ⟨(hsub n hμ).1, measurePreserving_of_mem (hsub n hμ)⟩)
        (V := mixValue det α (cutoff d c) q H) (fun A k ν hk hA hν hν0 hlim => by
          refine mixValue_le ha.2.1 ?_
          exact (frequency_limits_proof q H hq0 hq1 hH0 hH1).1 A k ν hk (fun j => hsub _ (hA j))
            hν hlim) hε
      filter_upwards [this] with n hn μ hμ
      rw [hV]
      exact hn μ hμ

/-- The limits over the whole class `𝒜(q,H)`. -/
theorem limit_sources (h0 : 0 < d) (h1 : d < 1) (det : Bool) {q H α : ℝ} {c : ℝ≥0∞} {a : ℕ → ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) (ha : Levels a α c) :
    Tendsto (fun n => worstPower (sources q H) (rejectProb (univP det d n) (a n)) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      ∀ N : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ),
        (∀ n, powerNull d n ⊆ N n ∧ N n ⊆ monotoneNull d n) →
        Tendsto (fun n => bestPower det (N n) (sources q H) (a n) - limitValue det d q H α c a n)
          atTop (𝓝 0) := by
  refine limit_of_subclass h0 h1 det hq0 hq1 hH0 hH1 ha (𝓑 := fun _ => sources q H)
    (fun _ => subset_rfl) (Eventually.of_forall fun n => ?_) ?_
  · obtain ⟨μ, hμ, -⟩ := sources_nonempty hq0 hq1 hH0 hH1 0
    exact ⟨μ, hμ⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn ν hν φ hφ
    exact worstPower_sources_le hq0 hq1 hH0 hH1 hν hn φ hφ

/-- The limits over the restricted Markov alternatives, for `H > 0`. -/
theorem limit_markovSources (h0 : 0 < d) (h1 : d < 1) (det : Bool) {q H α : ℝ} {c : ℝ≥0∞}
    {a : ℕ → ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hH0 : 0 < H) (hH1 : H ≤ Real.binEntropy q)
    (ha : Levels a α c) :
    Tendsto (fun n => worstPower (markovSources q H n) (rejectProb (univP det d n) (a n)) -
        limitValue det d q H α c a n) atTop (𝓝 0) ∧
      ∀ N : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ),
        (∀ n, powerNull d n ⊆ N n ∧ N n ⊆ monotoneNull d n) →
        Tendsto (fun n => bestPower det (N n) (markovSources q H n) (a n) -
          limitValue det d q H α c a n) atTop (𝓝 0) := by
  refine limit_of_subclass h0 h1 det hq0 hq1 hH0.le hH1 ha (𝓑 := fun n => markovSources q H n)
    (fun n => markovSources_subset q H n) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact markovSources_nonempty hq0 hq1 hH0 hH1 hn
  · filter_upwards [eventually_ge_atTop 1] with n hn ν hν φ hφ
    exact worstPower_markovSources_le hq0 hq1 hH0 hH1 hν hn φ hφ

/-! ### Classes defined by an evidence rate -/

lemma tendsto_of_sub {f : ℕ → ℝ} {V : ℝ} (h : Tendsto (fun n => f n - V) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 V) := by
  simpa using h.add_const V

lemma mean_mem_of_mem_rateClass {r : ℝ} {μ : Measure (ℕ → Bool)} (h : μ ∈ rateClass d r) :
    ∃ q H : ℝ, 0 < q ∧ q < 1 ∧ μ ∈ sources q H ∧ r ≤ surprisal d q := by
  obtain ⟨q, H, h0, h1, hμ, hr⟩ := h
  exact ⟨q, H, h0, h1, hμ, by linarith [entropyRate_nonneg hμ]⟩

/-- **Limits over the classes `ℬ_r`.** If `ℬ_r` is nonempty, then the worst power of `univP` over
`ℬ_r` tends to `G_s(p)`, and so does the best guaranteed power for every null between the
power-utility and the risk-averse null. -/
theorem limit_rateClass (h0 : 0 < d) (h1 : d < 1) (det : Bool) {r α : ℝ} {c : ℝ≥0∞} {a : ℕ → ℝ}
    (hne : (rateClass d r).Nonempty) (ha : Levels a α c) :
    Tendsto (fun n => worstPower (rateClass d r) (rejectProb (univP det d n) (a n))) atTop
        (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) ∧
      ∀ N : ∀ n : ℕ, Set ((Fin n → Bool) → ℝ),
        (∀ n, powerNull d n ⊆ N n ∧ N n ⊆ monotoneNull d n) →
        Tendsto (fun n => bestPower det (N n) (rateClass d r) (a n)) atTop
          (𝓝 (rateValue det α (cutoff d c) (rateClassMean d r))) := by
  have hz := le_cutoff (c := c) h0 h1
  have hz1 := cutoff_le_one (c := c) h0 h1
  have hz0 : 0 < cutoff d c := h0.trans_le hz
  have hzα : cutoff d c = 1 → α = 0 := fun h =>
    level_eq_zero_of_lt_cutoff h0 h1 ha (h1.trans_eq h.symm)
  set z := cutoff d c with hzdef
  set S : Set ℝ := {q | 0 < q ∧ q < 1 ∧ r ≤ surprisal d q} with hS
  have hSbdd : BddBelow S := ⟨0, fun q hq => hq.1.le⟩
  have hSne : S.Nonempty := by
    obtain ⟨μ, hμ⟩ := hne
    obtain ⟨q, H, hq0, hq1, -, hr⟩ := mean_mem_of_mem_rateClass hμ
    exact ⟨q, hq0, hq1, hr⟩
  set p := rateClassMean d r with hp
  have hp0 : 0 ≤ p := le_csInf hSne fun q hq => hq.1.le
  have hpS : ∀ q ∈ S, p ≤ q := fun q hq => csInf_le hSbdd hq
  have hp1 : p ≤ 1 := by
    obtain ⟨q, hq⟩ := hSne
    exact (hpS q hq).trans hq.2.1.le
  have hprob : ∀ μ ∈ rateClass d r, IsProbabilityMeasure μ := by
    rintro μ ⟨q, H, -, -, hμ, -⟩; exact hμ.1
  have key := sandwich h0 h1 det (𝓑 := fun _ => rateClass d r) (V := fun _ => rateValue det α z p)
    ha.eventually_mem (Eventually.of_forall fun _ => hne) (fun _ => hprob) (fun ε hε => ?_)
    fun ε hε => ?_
  · exact ⟨tendsto_of_sub key.1, fun N hN => tendsto_of_sub (key.2 N hN)⟩
  · -- a source of entropy rate zero with a frequency close to `p`
    have hcont := continuousOn_rateValue (det := det) ha.2.1 ha.2.2.1 hz0 hz1 hzα p ⟨hp0, hp1⟩
    obtain ⟨δ, hδ, hδ'⟩ := Metric.continuousWithinAt_iff.1 hcont (ε / 2) (half_pos hε)
    obtain ⟨q, hq, hqp⟩ := exists_lt_of_csInf_lt hSne (show sInf S < p + δ from lt_add_of_pos_right p hδ)
    have hdist := hδ' (x := q) ⟨hq.1.le, hq.2.1.le⟩ (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hpS q hq])
    rw [Real.dist_eq, abs_lt] at hdist
    have hent : 0 < Real.binEntropy q := Real.binEntropy_pos hq.1 hq.2.1
    have hcr : ¬ Critical d q 0 c := fun h => hent.ne h.1
    obtain ⟨ν, hν, hev⟩ := exists_feasible_power_le h0 h1 ha det hq.1 hq.2.1 le_rfl hent.le hcr
      (half_pos hε)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 φ hφ
    have hsub : sources q 0 ⊆ rateClass d r := fun μ hμ =>
      ⟨q, 0, hq.1, hq.2.1, hμ, by simpa using hq.2.2⟩
    obtain ⟨μ, hμ, -⟩ := sources_nonempty hq.1 hq.2.1 le_rfl hent.le 0
    have e1 := worstPower_anti (fun x => (hφ.1 x).1) ⟨μ, hμ⟩ hsub
    have e2 : worstPower (sources q 0) φ ≤ ∫ u, iidPower u φ ∂ν :=
      worstPower_sources_le hq.1 hq.2.1 le_rfl hent.le hν hn1 φ hφ.1
    have e3 := hn φ hφ
    rw [mixValue_zero_entropy ha.2.1 ha.2.2.1 hz0 hz1 hzα hq.1 hq.2.1] at e3
    linarith
  · refine eventually_forall_power_ge h0 h1 det ha (fun n => codeMass) (fun _ => rateClass d r)
      (fun n μ hμ => ?_) (V := rateValue det α z p) (fun A k ν hk hA hν hν0 hlim => ?_) hε
    · obtain ⟨q, H, -, -, hμ', -⟩ := hμ
      exact ⟨hμ'.1, measurePreserving_of_mem hμ'⟩
    · have hbound : ∀ u : ℝ, ‖max 0 (min 1 u)‖ ≤ 1 := fun u => by
        rw [Real.norm_of_nonneg (le_max_left _ _)]
        exact max_le zero_le_one (min_le_left _ _)
      have hcl : ∀ u ∈ Set.Icc (0 : ℝ) 1, max 0 (min 1 u) = u := fun u hu => by
        rw [min_eq_right hu.2, max_eq_right hu.1]
      let f : ℝ →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
        (fun u : ℝ => max 0 (min 1 u)) (by fun_prop) 1 hbound
      have hf : ∀ u ∈ Set.Icc (0 : ℝ) 1, f u = u := hcl
      have hmean : p ≤ ∫ u, u ∂ν := by
        have e : ∫ u, f u ∂ν = ∫ u, u ∂ν := by
          refine integral_congr_ae ?_
          have : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hν0
          filter_upwards [this] with u hu using hf u hu
        rw [← e]
        refine ge_of_tendsto (hlim f) ?_
        filter_upwards [hk.tendsto_atTop.eventually_ge_atTop 1] with j hj
        obtain ⟨q, H, hq0, hq1, hμ, hr⟩ := mean_mem_of_mem_rateClass (hA j)
        have := hμ.1
        have e2 : ∫ w, f (downFraction (k j) w) ∂(A j) = q := by
          rw [← hμ.2.2.1, ← integral_downFraction (measurePreserving_of_mem hμ) hj]
          exact integral_congr_ae (ae_of_all _ fun w =>
            hf _ ⟨downFraction_nonneg _ w, downFraction_le_one _ w⟩)
        rw [e2]
        exact hpS q ⟨hq0, hq1, hr⟩
      have hmean1 : ∫ u, u ∂ν ≤ 1 := by
        have : ∀ᵐ u ∂ν, u ≤ 1 := by
          have : ∀ᵐ u ∂ν, u ∈ Set.Icc (0 : ℝ) 1 := by rw [ae_iff]; exact hν0
          filter_upwards [this] with u hu using hu.2
        calc ∫ u, u ∂ν ≤ ∫ _, (1 : ℝ) ∂ν := by
              exact integral_mono_ae (integrable_of_carried hν0 continuous_id)
                (integrable_const _) this
          _ = 1 := by simp
      exact (monotoneOn_rateValue ha.2.1 ha.2.2.1 hz0 hz1 ⟨hp0, hp1⟩
        ⟨hp0.trans hmean, hmean1⟩ hmean).trans
        (rateValue_le_integral_cost ha.2.1 ha.2.2.1 hz0 hz1 hzα hν0)

end

end OnePriceHistoryVersusEveryRisk
