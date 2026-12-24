/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Sandwich
public import OnePriceHistoryVersusEveryRisk.Horizon
public import OnePriceHistoryVersusEveryRisk.PrefixExt

/-!
# Evidence rates of the attaining p-value, the hidden rate and the worked example
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

variable {d : ℝ}

lemma between_monotoneNull (h0 : 0 < d) (h1 : d < 1) (n : ℕ) :
    powerNull d n ⊆ monotoneNull d n ∧ monotoneNull d n ⊆ monotoneNull d n :=
  ⟨powerNull_subset_monotoneNull h0 h1, subset_rfl⟩

lemma between_powerNull (h0 : 0 < d) (h1 : d < 1) (n : ℕ) :
    powerNull d n ⊆ powerNull d n ∧ powerNull d n ⊆ monotoneNull d n :=
  ⟨subset_rfl, powerNull_subset_monotoneNull h0 h1⟩

lemma IsTypedPValue.anti {det : Bool} {n : ℕ} {N N' : Set ((Fin n → Bool) → ℝ)}
    {p : (Fin n → Bool) → ℝ → ℝ} (h : IsTypedPValue det N p) (hN : N' ⊆ N) :
    IsTypedPValue det N' p :=
  ⟨h.1, h.2.1, h.2.2.1, fun P hP => h.2.2.2 P (hN hP)⟩

lemma IsTypedPValue.toFalse {det : Bool} {n : ℕ} {N : Set ((Fin n → Bool) → ℝ)}
    {p : (Fin n → Bool) → ℝ → ℝ} (h : IsTypedPValue det N p) : IsTypedPValue false N p :=
  ⟨h.1, h.2.1, fun hf => absurd hf (by simp), h.2.2.2⟩

/-- For a deterministic p-value the rejection probability is the indicator of rejection. -/
lemma IsTypedPValue.rejectProb_eq {n : ℕ} {N : Set ((Fin n → Bool) → ℝ)}
    {p : (Fin n → Bool) → ℝ → ℝ} (h : IsTypedPValue true N p) (a : ℝ) (x : Fin n → Bool) :
    rejectProb p a x = if p x 0 ≤ a then 1 else 0 := by
  split_ifs with hx
  · exact rejectProb_eq_one fun t => (h.2.2.1 rfl x t 0).trans_le hx
  · have : {t | p x t ≤ a} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rwa [h.2.2.1 rfl x t 0]
    simp [rejectProb, this]

/-- A probability law on infinite histories is determined by its prefix laws; if they are the product
laws, the source is `iidSource q`. -/
lemma eq_iidSource_of_prefixLaw {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {μ : Measure (ℕ → Bool)}
    [IsProbabilityMeasure μ] (h : ∀ (n : ℕ) (x : Fin n → Bool), prefixLaw μ n x = iidMass q x) :
    μ = iidSource q := by
  have := isProbabilityMeasure_iidSource h0 h1
  refine measure_ext_firstMoves 0 fun n _ x => ?_
  have e : prefixLaw μ n x = prefixLaw (iidSource q) n x := by rw [h, prefixLaw_iidSource h0 h1]
  exact (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 e

/-! ### The evidence rate of the attaining p-value -/

lemma evidenceRate_anti {n : ℕ} {s t : ℝ} (h : s ≤ t) : evidenceRate n t ≤ evidenceRate n s := by
  unfold evidenceRate
  refine EReal.div_le_div_right_of_nonneg (by exact_mod_cast Nat.zero_le n) ?_
  exact EReal.neg_le_neg_iff.2 (ENNReal.log_monotone (ENNReal.ofReal_le_ofReal h))

lemma evidenceRate_exp {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    evidenceRate n (Real.exp (-(n * b))) = (b : EReal) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [evidenceRate, ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp,
    show (n : EReal) = ((n : ℝ) : EReal) from rfl, ← EReal.coe_neg, ← EReal.coe_div, neg_neg,
    mul_div_cancel_left₀ _ hn']

/-- Almost surely the evidence rate of `univP` is eventually at least `ℓ_d(q) - H - ε`, for every
`ε > 0` and for every value of the uniform draws. -/
lemma ae_evidenceRate_ge (h0 : 0 < d) (h1 : d < 1) (det : Bool) {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {μ : Measure (ℕ → Bool)} (hμ : μ ∈ sources q H) :
    ∀ᵐ w ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      ((surprisal d q - H - ε : ℝ) : EReal) ≤ evidenceRate n (univP det d n (firstMoves n w) t) := by
  filter_upwards [code_rate h0 h1 hq0 hq1 hμ] with w hw ε hε
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 3) * Real.exp (-(n * (ε / 2)))) atTop (𝓝 0) := by
    have e1 : Tendsto (fun n : ℕ => (n : ℝ) * (ε / 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (half_pos hε)
    have e2 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp e1
    have e3 := (Real.tendsto_exp_neg_atTop_nhds_zero).comp e1
    have e4 := (e2.const_mul (2 / ε)).add (e3.const_mul 3)
    simp only [mul_zero, add_zero] at e4
    refine e4.congr fun n => ?_
    simp only [Function.comp, pow_one]
    field_simp
  filter_upwards [hw (ε / 2) (half_pos hε), hlim.eventually_le_const one_pos,
    eventually_ge_atTop 1] with n hn hn2 hn1 t
  rw [← evidenceRate_exp hn1]
  refine evidenceRate_anti ?_
  set x := firstMoves n w
  have hQ := codeMass_pos x
  have hle : univP det d n x t ≤ supLikelihood (monotoneNull d n) x / codeMass x / wgt n :=
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))).trans
      (div_le_div_of_nonneg_right (min_le_right _ _) (wgt_pos n).le)
  refine hle.trans ?_
  have h2 : supLikelihood (monotoneNull d n) x / codeMass x ≤
      Real.exp (-(n * (surprisal d q - H - ε / 2))) := (div_le_iff₀ hQ).2 hn
  rw [wgt, div_div_eq_mul_div, div_one]
  calc supLikelihood (monotoneNull d n) x / codeMass x * ((n : ℝ) + 3)
      ≤ Real.exp (-(n * (surprisal d q - H - ε / 2))) * ((n : ℝ) + 3) := by gcongr
    _ = ((n : ℝ) + 3) * Real.exp (-(n * (ε / 2))) * Real.exp (-(n * (surprisal d q - H - ε))) := by
        rw [mul_assoc, ← Real.exp_add, mul_comm]; ring_nf
    _ ≤ 1 * Real.exp (-(n * (surprisal d q - H - ε))) := by gcongr
    _ = _ := one_mul _

/-- **The evidence rate of the attaining p-value.** For a source in `𝒜(q,H)` with `0 < q < 1`, almost
surely over the history and one uniform draw used at all horizons, `-n⁻¹ log univP` tends to
`ℓ_d(q) - H`. -/
theorem ae_tendsto_evidenceRate (h0 : 0 < d) (h1 : d < 1) (det : Bool) {q H : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) {μ : Measure (ℕ → Bool)} (hμ : μ ∈ sources q H) :
    ∀ᵐ s ∂(μ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))),
      Tendsto (fun n => evidenceRate n (univP det d n (firstMoves n s.1) s.2)) atTop
        (𝓝 ((surprisal d q - H : ℝ) : EReal)) := by
  have hP := hμ.1
  set U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1) with hU
  have hc : Measurable fun (t : ℝ) (_ : ℕ) => t := by fun_prop
  have hρ : IsProbabilityMeasure (U.map fun (t : ℝ) (_ : ℕ) => t) :=
    (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have hcon := evidence_rate_converse_proof d h0 h1 q H hq0 hq1 μ hμ (univP det d)
    (fun n => ((isTypedPValue_univP h0 h1 det n).toFalse.anti (powerNull_subset_monotoneNull h0 h1)))
    (U.map fun (t : ℝ) (_ : ℕ) => t) hρ (fun n => by
      rw [Measure.map_map (measurable_pi_apply n) hc]
      exact Measure.map_id)
  have hprod : μ.prod (U.map fun (t : ℝ) (_ : ℕ) => t) =
      (μ.prod U).map (Prod.map id fun (t : ℝ) (_ : ℕ) => t) := by
    rw [← Measure.map_prod_map _ _ measurable_id hc, Measure.map_id]
  rw [hprod] at hcon
  have hcon' := ae_of_ae_map (measurable_id.prodMap hc).aemeasurable hcon
  have hlow : ∀ᵐ s ∂(μ.prod U), ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ t : ℝ,
      ((surprisal d q - H - ε : ℝ) : EReal) ≤ evidenceRate n (univP det d n (firstMoves n s.1) t) :=
    Measure.quasiMeasurePreserving_fst.ae (ae_evidenceRate_ge h0 h1 det hq0 hq1 hμ)
  filter_upwards [hcon', hlow] with s hs1 hs2
  refine tendsto_of_le_liminf_of_limsup_le ?_ hs1
  refine EReal.ge_of_forall_gt_iff_ge.1 fun z hz => ?_
  have hz' : z < surprisal d q - H := by exact_mod_cast hz
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hs2 (surprisal d q - H - z) (by linarith)] with n hn
  simpa using hn s.2

/-! ### A source can hide its rate -/

theorem hidden_rate_aux (h0 : 0 < d) (h1 : d < 1) {q H : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy q) (hqd : q ≤ d) {n : ℕ} (det : Bool) {a : ℝ}
    (ha : 0 ≤ a) {N : Set ((Fin n → Bool) → ℝ)} (hN : powerNull d n ⊆ N) :
    bestPower det N (sources q H) a ≤ a := by
  obtain ⟨μ, hμ, hx⟩ := sources_nonempty hq0 hq1 hH0 hH1 n
  refine bestPower_le ha fun φ hφ => (worstPower_le (fun x => (hφ.1 x).1) hμ).trans ?_
  simp_rw [hx]
  exact hφ.2.2 _ (hN ⟨q, hq0, hqd, fun _ => rfl⟩)

lemma surprisal_of_le {q : ℝ} (hqd : q ≤ d) : surprisal d q = Real.binEntropy q := by
  rw [surprisal, min_eq_left hqd, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    Real.negMulLog, Real.negMulLog]
  ring

/-- For `0 < α < d` and `0 < p < d` the class limits `G_s(p)` at cutoff `d` are `α p / d` for
deterministic tests and `α` for randomized tests. -/
lemma rateValue_low {α p : ℝ} (hα : α < d) (hp : p < d) :
    rateValue true α d p = α * p / d ∧ rateValue false α d p = α := by
  simp [rateValue, hα, hp.le, not_le.2 hα]

/-! ### The example `d = 1/4`, `q = 1/2` -/

lemma levels_inv : Levels (fun n : ℕ => 1 / ((n : ℝ) + 1)) 0 0 := by
  refine ⟨fun n hn => ⟨by positivity, ?_⟩, le_rfl, zero_lt_one,
    tendsto_one_div_add_atTop_nhds_zero_nat, ?_⟩
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_lt_one (by positivity)]; linarith
  · have h2 : Tendsto (fun x : ℝ => Real.log (x + 1) / x) atTop (𝓝 0) := by
      have hlog : (fun x : ℝ => Real.log (x + 1)) =O[atTop] fun x => Real.log x := by
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop 2] with x hx
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← Real.log_rpow (by linarith)]
        refine Real.log_le_log (by linarith) ?_
        rw [Real.rpow_two]; nlinarith
      exact (hlog.trans_isLittleO Real.isLittleO_log_id_atTop).tendsto_div_nhds_zero
    have h3 := ENNReal.tendsto_ofReal (h2.comp tendsto_natCast_atTop_atTop)
    rw [ENNReal.ofReal_zero] at h3
    refine h3.congr fun n => ?_
    simp [Real.log_inv]

lemma quarter_not_critical (H : ℝ) : ¬ Critical (1 / 4) (1 / 2) H 0 := by
  rintro ⟨-, -, h⟩
  have := klBin_pos (d := 1 / 4) (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  exact absurd h.symm (ENNReal.ofReal_pos.2 this).ne'

/-- The limits of the example for one entropy rate and one type of test, for both nulls. -/
lemma quarter_limit (det : Bool) {H v : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ Real.binEntropy (1 / 2))
    (hv : mixValue det 0 (1 / 4) (1 / 2) H = v) :
    Tendsto (fun n : ℕ => bestPower det (monotoneNull (1 / 4) n) (sources (1 / 2) H)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 v) ∧
      Tendsto (fun n : ℕ => bestPower det (powerNull (1 / 4) n) (sources (1 / 2) H)
        (1 / ((n : ℝ) + 1))) atTop (𝓝 v) := by
  have h0 : (0 : ℝ) < 1 / 4 := by norm_num
  have h1 : (1 / 4 : ℝ) < 1 := by norm_num
  have h := (limit_sources h0 h1 det (q := 1 / 2) (by norm_num) (by norm_num) hH0 hH1 levels_inv).2
  have hV : ∀ n, limitValue det (1 / 4) (1 / 2) H 0 0 (fun n : ℕ => 1 / ((n : ℝ) + 1)) n = v := by
    intro n
    rw [limitValue, ite_eq_right (quarter_not_critical H), cutoff_zero h0 h1, hv]
  simp_rw [hV] at h
  exact ⟨tendsto_of_sub (h _ (between_monotoneNull h0 h1)), tendsto_of_sub (h _ (between_powerNull h0 h1))⟩

end

end OnePriceHistoryVersusEveryRisk
