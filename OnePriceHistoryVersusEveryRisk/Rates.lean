/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.CodeRate
public import OnePriceHistoryVersusEveryRisk.Converse
public import OnePriceHistoryVersusEveryRisk.Divergence

/-!
# Evidence rates

The rate `ℓ_d(q) - H` of a source is nonnegative, it vanishes only for independent moves with `q ≤ d`, and
no sequence of p-values valid for the power-utility null has a larger evidence rate.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-! ### The rate of a source -/

/-- `ℓ_d(q)` is the binary entropy of `q` plus the divergence of `q` from `t = min(q,d)`. -/
lemma surprisal_eq {d q : ℝ} (hd0 : 0 < d) (hq0 : 0 < q) (hq1 : q < 1) :
    surprisal d q = Real.binEntropy q + klBin q (min q d) := by
  rw [klBin_eq (lt_min hq0 hd0) ((min_le_left _ _).trans_lt hq1) hq0.le hq1.le, surprisal]
  ring

lemma rate_nonneg {d q H : ℝ} (hd0 : 0 < d) (hq0 : 0 < q) (hq1 : q < 1)
    {μ : Measure (ℕ → Bool)} (hμ : μ ∈ sources q H) : 0 ≤ surprisal d q - H := by
  have h1 := klBin_nonneg (lt_min hq0 hd0) ((min_le_left q d).trans_lt hq1) hq0.le hq1.le
  rw [surprisal_eq hd0 hq0 hq1]
  linarith [entropyRate_le hμ]

/-- **When the evidence rate is zero.** For a source in `𝒜(q,H)` with `0 < q < 1`, the rate
`ℓ_d(q) - H` is nonnegative. It is zero exactly when `q ≤ d` and every prefix has the product law
`B_{n,q}`. -/
theorem evidence_rate_eq_zero_iff_proof (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H) :
    0 ≤ surprisal d q - H ∧
      (surprisal d q - H = 0 ↔
        q ≤ d ∧ ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) := by
  have hR := rate_nonneg hd0 hq0 hq1 hμ
  refine ⟨hR, ?_⟩
  have ht0 : 0 < min q d := lt_min hq0 hd0
  have ht1 : min q d < 1 := (min_le_left q d).trans_lt hq1
  have h1 := klBin_nonneg ht0 ht1 hq0.le hq1.le
  have h2 := entropyRate_le hμ
  rw [surprisal_eq hd0 hq0 hq1]
  constructor
  · intro h
    have hH : H = Real.binEntropy q := by linarith
    have hqd : q ≤ d := by
      by_contra hcon
      have hne : q ≠ min q d := by rw [min_eq_right (not_le.1 hcon).le]; exact (not_le.1 hcon).ne'
      linarith [klBin_pos ht0 ht1 hq0.le hq1.le hne]
    subst hH
    exact ⟨hqd, prefixLaw_eq_iidMass hμ⟩
  · rintro ⟨hqd, hiid⟩
    have hk : klBin q (min q d) = 0 := by rw [min_eq_left hqd]; exact klBin_self hq0 hq1
    have hlim : Tendsto (fun n : ℕ => wordEntropy (prefixLaw μ n) / n) atTop
        (𝓝 (Real.binEntropy q)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := by positivity
      have h3 : prefixLaw μ n = fun x => iidMass q x := funext (hiid n)
      rw [h3, wordEntropy_iidMass]
      field_simp
    rw [tendsto_nhds_unique hμ.2.2.2 hlim, hk]
    ring

/-! ### The converse -/

/-- Almost surely, for all large `n`, the likelihood ratio of the source to the product law with
parameter `t = min(q,d)` is at most `e^{n(R + ε)}`, where `R = ℓ_d(q) - H`. -/
lemma ae_ownMass_le_iidMass {d q H : ℝ} (hd0 : 0 < d) (hq0 : 0 < q) (hq1 : q < 1)
    {μ : Measure (ℕ → Bool)} (hμ : μ ∈ sources q H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂μ, ∀ᶠ n : ℕ in atTop, prefixLaw μ n (firstMoves n w) ≤
      Real.exp (n * (surprisal d q - H + ε)) * iidMass (min q d) (firstMoves n w) := by
  have ht0 : 0 < min q d := lt_min hq0 hd0
  have ht1 : min q d < 1 := (min_le_left q d).trans_lt hq1
  filter_upwards [ae_ownMass_le_exp hμ, ae_tendsto_downFraction hμ] with w h1 h2
  have hB := tendsto_log_iidMass ht0 ht1 h2 (tendsto_const_nhds (x := min q d))
  have hS : q * Real.log (min q d) + (1 - q) * Real.log (1 - min q d) = -surprisal d q := by
    unfold surprisal; ring
  rw [hS] at hB
  filter_upwards [h1 (ε / 2) (by positivity), eventually_gt_atTop 0,
    hB.eventually (lt_mem_nhds (show -surprisal d q - ε / 2 < -surprisal d q by linarith))]
    with n a1 hn a2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hpos : 0 < iidMass (min q d) (firstMoves n w) := iidMass_pos ht0 ht1 _
  refine a1.trans ?_
  rw [lt_div_iff₀ hn'] at a2
  rw [← Real.exp_log hpos, ← Real.exp_add, Real.exp_le_exp]
  nlinarith

/-- The probability that a valid p-value is at most `e^{-n(r + 2δ)}` while the likelihood ratio of the
source to the product law with parameter `t ∈ (0,d]` is at most `e^{n(r + δ)}` is at most
`e^{-nδ}`. -/
lemma measure_small_pvalue_le {d t r δ : ℝ} (ht0 : 0 < t) (htd : t ≤ d) (hd1 : d < 1)
    (hr : 0 ≤ r) (hδ : 0 < δ) {μ : Measure (ℕ → Bool)} [IsProbabilityMeasure μ] {n : ℕ}
    {v : (Fin n → Bool) → ℝ → ℝ} (hv : IsTypedPValue false (powerNull d n) v)
    {ρ : Measure (ℕ → ℝ)} [IsProbabilityMeasure ρ]
    (hρu : ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    (μ.prod ρ) {s | prefixLaw μ n (firstMoves n s.1) ≤
        Real.exp (n * (r + δ)) * iidMass t (firstMoves n s.1) ∧
      v (firstMoves n s.1) (s.2 n) ≤ Real.exp (-(n * (r + 2 * δ)))} ≤
      ENNReal.ofReal (Real.exp (-δ) ^ n) := by
  classical
  set lev := Real.exp (-(n * (r + 2 * δ))) with hlev
  have hlev1 : lev ≤ 1 := by
    rw [hlev, Real.exp_le_one_iff]
    have : 0 ≤ (n : ℝ) * (r + 2 * δ) := by positivity
    linarith
  have hB : ∀ x : Fin n → Bool, 0 ≤ iidMass t x := fun x =>
    iidMass_nonneg ht0.le (htd.trans hd1.le) x
  have hrej : ∀ x, 0 ≤ rejectProb v lev x := fun x => measureReal_nonneg
  have hdraw : ∀ x : Fin n → Bool, ρ {τ | v x (τ n) ≤ lev} =
      ENNReal.ofReal (rejectProb v lev x) := by
    intro x
    have hm : MeasurableSet {u : ℝ | v x u ≤ lev} := measurableSet_le (hv.2.1 x) measurable_const
    have h := Measure.map_apply (μ := ρ) (measurable_pi_apply n : Measurable fun t : ℕ → ℝ => t n) hm
    rw [hρu] at h
    rw [rejectProb, ofReal_measureReal, h]
    rfl
  have hsub : {s : (ℕ → Bool) × (ℕ → ℝ) | prefixLaw μ n (firstMoves n s.1) ≤
        Real.exp (n * (r + δ)) * iidMass t (firstMoves n s.1) ∧
      v (firstMoves n s.1) (s.2 n) ≤ lev} ⊆
      ⋃ x : Fin n → Bool, {w | firstMoves n w = x ∧ prefixLaw μ n x ≤
        Real.exp (n * (r + δ)) * iidMass t x} ×ˢ {τ | v x (τ n) ≤ lev} := by
    rintro ⟨w, τ⟩ ⟨h1, h2⟩
    exact Set.mem_iUnion.2 ⟨firstMoves n w, ⟨rfl, h1⟩, h2⟩
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  have hterm : ∀ x : Fin n → Bool, (μ.prod ρ) ({w | firstMoves n w = x ∧ prefixLaw μ n x ≤
        Real.exp (n * (r + δ)) * iidMass t x} ×ˢ {τ | v x (τ n) ≤ lev}) ≤
      ENNReal.ofReal (Real.exp (n * (r + δ)) * (iidMass t x * rejectProb v lev x)) := by
    intro x
    rw [Measure.prod_prod, hdraw]
    by_cases hx : prefixLaw μ n x ≤ Real.exp (n * (r + δ)) * iidMass t x
    · have h1 : μ {w | firstMoves n w = x ∧ prefixLaw μ n x ≤
          Real.exp (n * (r + δ)) * iidMass t x} = ENNReal.ofReal (prefixLaw μ n x) := by
        rw [prefixLaw, ofReal_measureReal]
        exact congrArg μ (Set.ext fun w => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩)
      rw [h1, ← ENNReal.ofReal_mul (prefixLaw_nonneg _ _ _), ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hx (hrej x))
    · simp [hx]
  refine (Finset.sum_le_sum fun x _ => hterm x).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun x _ =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (hB x) (hrej x)), ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have hval := hv.2.2.2 (iidMass t) ⟨t, ht0, htd, fun x => rfl⟩ lev (Real.exp_pos _).le hlev1
  refine (mul_le_mul_of_nonneg_left hval (Real.exp_pos _).le).trans (le_of_eq ?_)
  rw [hlev, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1
  ring

lemma evidenceRate_le {n : ℕ} (hn : 0 < n) {t b : ℝ} (h : Real.exp (-(n * b)) < t) :
    evidenceRate n t ≤ ((b : ℝ) : EReal) := by
  have ht : 0 < t := (Real.exp_pos _).trans h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : -(n * b) < Real.log t := (Real.lt_log_iff_exp_lt ht).2 h
  rw [evidenceRate, ENNReal.log_ofReal_of_pos ht, show (n : EReal) = ((n : ℝ) : EReal) from rfl,
    ← EReal.coe_neg, ← EReal.coe_div, EReal.coe_le_coe_iff, div_le_iff₀ hn']
  linarith

/-- **No valid sequence has a larger evidence rate.** Let `μ` be a source in `𝒜(q,H)` with
`0 < q < 1`, and let `v_n` be p-values of either type, valid for the power-utility null at every
horizon. The uniform draws `t_n` are independent of the history and may have any joint law `ρ` with
uniform marginals, for example one draw used at all horizons. Then almost surely
`limsup -n⁻¹ log v_n ≤ ℓ_d(q) - H`. -/
theorem evidence_rate_converse_proof (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (q H : ℝ) (hq0 : 0 < q)
    (hq1 : q < 1) (μ : Measure (ℕ → Bool)) (hμ : μ ∈ sources q H)
    (v : ∀ n : ℕ, (Fin n → Bool) → ℝ → ℝ) (hv : ∀ n, IsTypedPValue false (powerNull d n) (v n))
    (ρ : Measure (ℕ → ℝ)) (hρ : IsProbabilityMeasure ρ)
    (hρu : ∀ n, ρ.map (fun t => t n) = volume.restrict (Set.Icc (0 : ℝ) 1)) :
    ∀ᵐ s ∂(μ.prod ρ), limsup (fun n => evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
      ((surprisal d q - H : ℝ) : EReal) := by
  have := hμ.1
  have ht0 : 0 < min q d := lt_min hq0 hd0
  have hR := rate_nonneg hd0 hq0 hq1 hμ
  have key : ∀ j : ℕ, ∀ᵐ s ∂(μ.prod ρ), limsup (fun n =>
      evidenceRate n (v n (firstMoves n s.1) (s.2 n))) atTop ≤
        ((surprisal d q - H + 2 * (1 / ((j : ℝ) + 1)) : ℝ) : EReal) := by
    intro j
    have hδ : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
    have hsum : ∑' n : ℕ, (μ.prod ρ) {s | prefixLaw μ n (firstMoves n s.1) ≤
        Real.exp (n * (surprisal d q - H + 1 / ((j : ℝ) + 1))) *
          iidMass (min q d) (firstMoves n s.1) ∧
        v n (firstMoves n s.1) (s.2 n) ≤
          Real.exp (-(n * (surprisal d q - H + 2 * (1 / ((j : ℝ) + 1)))))} ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n =>
        measure_small_pvalue_le ht0 (min_le_right _ _) hd1 hR hδ (hv n) (hρu n))
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)]
      · exact ENNReal.ofReal_ne_top
      · exact summable_geometric_of_lt_one (Real.exp_pos _).le
          (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hδ))
    filter_upwards [ae_eventually_notMem hsum, Measure.quasiMeasurePreserving_fst.ae
      (ae_ownMass_le_iidMass hd0 hq0 hq1 hμ hδ)] with s h1 h2
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [h1, h2, eventually_gt_atTop 0] with n a1 a2 hn
    refine evidenceRate_le hn (not_le.1 fun hle => a1 ⟨a2, hle⟩)
  filter_upwards [ae_all_iff.2 key] with s hs
  have hlim : Tendsto (fun j : ℕ => ((surprisal d q - H + 2 * (1 / ((j : ℝ) + 1)) : ℝ) : EReal))
      atTop (𝓝 ((surprisal d q - H : ℝ) : EReal)) := by
    refine (continuous_coe_real_ereal.tendsto _).comp ?_
    have h := tendsto_const_nhds (x := surprisal d q - H).add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)
    simpa using h
  exact ge_of_tendsto' hlim hs


end

end OnePriceHistoryVersusEveryRisk
