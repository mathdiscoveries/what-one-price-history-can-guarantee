/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Lower
public import OnePriceHistoryVersusEveryRisk.Normal

/-!
# The critical case for independent moves

Let `0 < d < q < 1`. Up to an error that tends to zero uniformly in the level `a > 0`, no test with
rejection probability at most `a` under `B_{n,d}` has rejection probability above `criticalValue d q n a`
under `B_{n,q}`, and the combined p-value has at least this rejection probability at level `a`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal

noncomputable section

variable {d q : ℝ} {n : ℕ}

/-- The slope `log(q(1-d)/(d(1-q)))` of the log likelihood ratio in the down count. -/
def ratioSlope (d q : ℝ) : ℝ := Real.log (q * (1 - d) / (d * (1 - q)))

lemma ratioSlope_pos (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) : 0 < ratioSlope d q := by
  refine Real.log_pos ?_
  rw [one_lt_div (by nlinarith)]; nlinarith

/-- The log likelihood ratio `Z_n(x) = log (B_{n,q}(x) / B_{n,d}(x))`. -/
def logRatio (d q : ℝ) (x : Fin n → Bool) : ℝ :=
  n * klBin q d + ((downCount x : ℝ) - n * q) * ratioSlope d q

lemma iidMass_eq_exp_logRatio (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) (hn : 1 ≤ n)
    (x : Fin n → Bool) : iidMass q x = Real.exp (logRatio d q x) * iidMass d x := by
  rw [iidMass_eq_exp_mul h0 (hdq.trans h1) (h0.trans hdq) h1 hn x]
  have : (n : ℝ) ≠ 0 := by positivity
  congr 2
  unfold logRatio ratioSlope
  field_simp

/-- The standard deviation `√(n q (1 - q)) log(q (1 - d)/(d (1 - q)))` of the log likelihood ratio. -/
def critScale (d q : ℝ) (n : ℕ) : ℝ := √(n * q * (1 - q)) * ratioSlope d q

lemma critScale_pos (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) (hn : 1 ≤ n) : 0 < critScale d q n := by
  have hq : 0 < q := h0.trans hdq
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have : 0 < 1 - q := by linarith
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (ratioSlope_pos h0 hdq h1)

lemma critScale_eq (d q : ℝ) (n : ℕ) : critScale d q n = √n * critScale d q 1 := by
  unfold critScale
  rw [mul_assoc, Real.sqrt_mul (Nat.cast_nonneg n)]
  simp [mul_assoc]

lemma criticalValue_eq (d q : ℝ) (n : ℕ) (a : ℝ) :
    criticalValue d q n a = normalCdf ((n * klBin q d + Real.log a) / critScale d q n) := rfl

/-- The probability under `B_{n,q}` that the log likelihood ratio is at least `t`. -/
def ratioTail (d q : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  ∑ x : Fin n → Bool, if t ≤ logRatio d q x then iidMass q x else 0

/-- Uniform normal approximation for the log likelihood ratio. -/
lemma eventually_ratioTail (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t,
      |ratioTail d q n t - normalCdf ((n * klBin q d - t) / critScale d q n)| ≤ ε := by
  have hq : 0 < q := h0.trans hdq
  have hP := isProbabilityMeasure_iidSource hq.le h1.le
  filter_upwards [eventually_stdCount_tail hq h1 hε, eventually_ge_atTop 1] with n hn hn1 t
  have hs := critScale_pos h0 hdq h1 hn1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  have hv : 0 < √(n * (q * (1 - q))) := Real.sqrt_pos.2 (mul_pos hn' (mul_pos hq (by linarith)))
  have hsl := ratioSlope_pos h0 hdq h1
  have e : ratioTail d q n t =
      (iidSource q).real {w | (t - n * klBin q d) / critScale d q n ≤ stdCount q n w} := by
    have h := integral_firstMoves (μ := iidSource q) (n := n)
      fun x => if t ≤ logRatio d q x then (1 : ℝ) else 0
    simp only [prefixLaw_iidSource hq.le h1.le, mul_ite, mul_one, mul_zero] at h
    rw [ratioTail, ← h]
    have hm : MeasurableSet {w | (t - n * klBin q d) / critScale d q n ≤ stdCount q n w} :=
      measurableSet_le measurable_const (measurable_stdCount q n)
    rw [← integral_indicator_one hm]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    have hiff : t ≤ logRatio d q (firstMoves n w) ↔
        (t - n * klBin q d) / critScale d q n ≤ stdCount q n w := by
      rw [div_le_iff₀ hs, stdCount, critScale, mul_assoc (n : ℝ), logRatio]
      have : (√(n * (q * (1 - q))))⁻¹ * ((downCount (firstMoves n w) : ℝ) - n * q) *
          (√(n * (q * (1 - q))) * ratioSlope d q) =
          ((downCount (firstMoves n w) : ℝ) - n * q) * ratioSlope d q := by
        field_simp
      rw [this, sub_le_iff_le_add, add_comm]
    simp only [Set.indicator, Set.mem_ofPred_eq, hiff, Pi.one_apply]
  rw [e]
  have h2 := hn ((t - n * klBin q d) / critScale d q n)
  rwa [← neg_div, neg_sub] at h2

lemma tendsto_shift_div (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) {r : ℕ → ℝ}
    (hr : Tendsto (fun n : ℕ => r n / √n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => r n / critScale d q n) atTop (𝓝 0) := by
  have := hr.div_const (critScale d q 1)
  rw [zero_div] at this
  refine this.congr fun n => ?_
  rw [critScale_eq d q n, div_div]

/-- The normal approximation at a threshold `-log a + r n` with `r n = o(√n)`, uniformly in the
level `a`. -/
lemma eventually_ratioTail_shift (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) {r : ℕ → ℝ}
    (hr : Tendsto (fun n : ℕ => r n / √n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a, |ratioTail d q n (-Real.log a + r n) - criticalValue d q n a| ≤ ε := by
  have h2 := (tendsto_shift_div h0 hdq h1 hr).abs
  rw [abs_zero] at h2
  filter_upwards [eventually_ratioTail h0 hdq h1 (half_pos hε),
    h2.eventually_le_const (half_pos hε)] with n hn hn2 a
  have e1 := hn (-Real.log a + r n)
  have e2 := normalCdf_abs_sub_le ((n * klBin q d + Real.log a) / critScale d q n)
    ((n * klBin q d - (-Real.log a + r n)) / critScale d q n)
  have e3 : (n * klBin q d - (-Real.log a + r n)) / critScale d q n -
      (n * klBin q d + Real.log a) / critScale d q n = -(r n / critScale d q n) := by ring
  rw [e3, abs_neg] at e2
  rw [criticalValue_eq]
  calc _ ≤ |ratioTail d q n (-Real.log a + r n) -
          normalCdf ((n * klBin q d - (-Real.log a + r n)) / critScale d q n)| +
        |normalCdf ((n * klBin q d - (-Real.log a + r n)) / critScale d q n) -
          normalCdf ((n * klBin q d + Real.log a) / critScale d q n)| := abs_sub_le _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add e1 (e2.trans hn2)
    _ = ε := add_halves ε

/-- The rejection probability under `B_{n,q}` is at most `P(Z_n ≥ t)` under `B_{n,q}` plus `e^t` times
the rejection probability under `B_{n,d}`, where `Z_n` is the log likelihood ratio. -/
lemma iidPower_le_ratioTail (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) (hn : 1 ≤ n) (t : ℝ)
    {φ : (Fin n → Bool) → ℝ} (hφ : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1) :
    iidPower q φ ≤ ratioTail d q n t + Real.exp t * iidPower d φ := by
  unfold iidPower ratioTail
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => ?_
  have hd := iidMass_pos h0 (hdq.trans h1) x
  have hq := iidMass_pos (h0.trans hdq) h1 x
  have he := Real.exp_pos t
  split_ifs with h
  · have := mul_nonneg he.le (mul_nonneg hd.le (hφ x).1)
    nlinarith [(hφ x).2]
  · push Not at h
    have h2 : iidMass q x ≤ Real.exp t * iidMass d x := by
      rw [iidMass_eq_exp_logRatio h0 hdq h1 hn x]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 h.le) hd.le
    nlinarith [(hφ x).1, mul_le_mul_of_nonneg_right h2 (hφ x).1]

/-- **Upper bound in the critical case**, uniformly in the level. -/
theorem eventually_iidPower_le_criticalValue (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : ℝ) (φ : (Fin n → Bool) → ℝ), 0 < a → (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) →
      iidPower d φ ≤ a → iidPower q φ ≤ criticalValue d q n a + ε := by
  have hs : Tendsto (fun n : ℕ => √(√(n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hr : Tendsto (fun n : ℕ => (-√(√(n : ℝ))) / √n) atTop (𝓝 0) := by
    have := hs.inv_tendsto_atTop.neg
    rw [neg_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h2 : 0 < √(√(n : ℝ)) := Real.sqrt_pos.2 (Real.sqrt_pos.2 hn')
    have h3 : √(√(n : ℝ)) * √(√(n : ℝ)) = √n := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    simp only [Pi.neg_apply, Pi.inv_apply]
    rw [neg_div, neg_inj, eq_div_iff (Real.sqrt_pos.2 hn').ne', inv_mul_eq_iff_eq_mul₀ h2.ne', h3]
  have he := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hs).eventually_le_const (half_pos hε)
  filter_upwards [eventually_ratioTail_shift h0 hdq h1 hr (half_pos hε), he,
    eventually_ge_atTop 1] with n hn hn2 hn1 a φ ha hφ hlev
  have h2 := iidPower_le_ratioTail h0 hdq h1 hn1 (-Real.log a + -√(√(n : ℝ))) hφ
  have h3 : Real.exp (-Real.log a + -√(√(n : ℝ))) * iidPower d φ ≤ ε / 2 := by
    rw [Real.exp_add, Real.exp_neg, Real.exp_log ha]
    have hp := (Real.exp_pos (-√(√(n : ℝ)))).le
    calc a⁻¹ * Real.exp (-√(√(n : ℝ))) * iidPower d φ ≤ a⁻¹ * Real.exp (-√(√(n : ℝ))) * a := by
          gcongr
      _ = Real.exp (-√(√(n : ℝ))) := by field_simp
      _ ≤ ε / 2 := hn2
  have h4 := (abs_le.1 (hn a)).2
  linarith

/-- **Lower bound in the critical case**, uniformly in the level: the binomial tail alone gives the
combined p-value this power. -/
theorem eventually_criticalValue_le (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) (det : Bool) {ε : ℝ}
    (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (a : ℝ) (Q : (Fin n → Bool) → ℝ), 0 < a →
      criticalValue d q n a - ε ≤ iidPower q (rejectProb (comboP det d Q) a) := by
  have hr : Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 3) / √n) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log (x + 3) / √x) atTop (𝓝 0) := by
      have hlog : (fun x : ℝ => Real.log (x + 3)) =O[atTop] fun x => Real.log x := by
        refine Asymptotics.IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop 3] with x hx
        rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)),
          Real.norm_of_nonneg (Real.log_nonneg (by linarith)), ← Real.log_rpow (by linarith)]
        refine Real.log_le_log (by linarith) ?_
        rw [Real.rpow_two]; nlinarith
      have h3 := (hlog.trans_isLittleO (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)))
      refine (h3.tendsto_div_nhds_zero).congr fun x => ?_
      rw [Real.sqrt_eq_rpow]
    exact h2.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ratioTail_shift h0 hdq h1 hr hε, eventually_ge_atTop 1]
    with n hn hn1 a Q ha
  have h2 := (abs_le.1 (hn a)).1
  refine le_trans (by linarith) (show ratioTail d q n (-Real.log a + Real.log ((n : ℝ) + 3)) ≤ _ from ?_)
  unfold ratioTail iidPower
  refine Finset.sum_le_sum fun x _ => ?_
  have hq := iidMass_pos (h0.trans hdq) h1 x
  split_ifs with h
  · rw [rejectProb_eq_one, mul_one]
    intro t
    refine (comboP_le_tail det Q x t).trans ?_
    have h3 := tailP_le_ratio h0 hdq.le h1 x
    have hd := iidMass_pos h0 (hdq.trans h1) x
    have h4 : iidMass d x / iidMass q x = Real.exp (-logRatio d q x) := by
      rw [iidMass_eq_exp_logRatio h0 hdq h1 hn1 x, Real.exp_neg]
      field_simp
    rw [h4] at h3
    have h5 : Real.exp (-logRatio d q x) ≤ a * wgt n := by
      calc _ ≤ Real.exp (Real.log a - Real.log ((n : ℝ) + 3)) := Real.exp_le_exp.2 (by linarith)
        _ = a * wgt n := by
          rw [Real.exp_sub, Real.exp_log ha, Real.exp_log (by positivity), wgt]; ring
    rw [div_le_iff₀ (wgt_pos n)]
    exact h3.trans h5
  · exact mul_nonneg hq.le (rejectProb_nonneg _ _ _)

/-! ### Oscillating levels -/

/-- The levels `exp(-n D + (-1)^n (D/2) √n)` with `D = D(q‖d)`. -/
def oscLevel (d q : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-(n * klBin q d) + (-1) ^ n * (klBin q d / 2) * √n)

lemma levels_oscLevel (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) :
    Levels (oscLevel d q) 0 (ENNReal.ofReal (klBin q d)) := by
  have hD : 0 < klBin q d := klBin_pos h0 (hdq.trans h1) (h0.trans hdq).le h1.le hdq.ne'
  set D := klBin q d with hDdef
  have hs : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hsign : ∀ n : ℕ, (-1 : ℝ) ^ n ≤ 1 ∧ -1 ≤ (-1 : ℝ) ^ n := by
    intro n; rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h] <;> norm_num
  have hle : ∀ n : ℕ, 1 ≤ n → -(n * D) + (-1) ^ n * (D / 2) * √n ≤ -(D / 2 * n) := by
    intro n hn
    have h2 : √(n : ℝ) ≤ n := by
      rw [Real.sqrt_le_left (by positivity)]
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith
    have h3 : (-1 : ℝ) ^ n * (D / 2) * √n ≤ 1 * (D / 2) * n :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hsign n).1 (by linarith)) h2 (Real.sqrt_nonneg _)
        (by linarith)
    linarith
  refine ⟨fun n hn => ⟨Real.exp_pos _, ?_⟩, le_rfl, zero_lt_one, ?_, ?_⟩
  · refine Real.exp_lt_one_iff.2 ((hle n hn).trans_lt ?_)
    have : (0 : ℝ) < n := by exact_mod_cast hn
    have := mul_pos (half_pos hD) this
    linarith
  · have h2 : Tendsto (fun n : ℕ => Real.exp (-(D / 2 * n))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos hD))
    refine squeeze_zero' (Eventually.of_forall fun n => (Real.exp_pos _).le) ?_ h2
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact Real.exp_le_exp.2 (hle n hn)
  · refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun n : ℕ => D - (-1) ^ n * (D / 2) * (√(n : ℝ))⁻¹) atTop (𝓝 D) := by
      have h3 : Tendsto (fun n : ℕ => (-1 : ℝ) ^ n * (D / 2) * (√(n : ℝ))⁻¹) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ => D / 2 * (√(n : ℝ))⁻¹) (fun n => ?_)
          (by simpa using hs.inv_tendsto_atTop.const_mul (D / 2))
        rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
          Real.norm_of_nonneg (half_pos hD).le, Real.norm_of_nonneg (by positivity)]
      simpa using h3.const_sub D
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : √(n : ℝ) * √(n : ℝ) = n := Real.mul_self_sqrt hn'.le
    have h5 : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
    rw [oscLevel, Real.log_exp, eq_div_iff hn'.ne', sub_mul]
    have h6 : (√(n : ℝ))⁻¹ * n = √n := by
      rw [inv_mul_eq_iff_eq_mul₀ h5.ne', h4]
    rw [mul_assoc _ (√(n : ℝ))⁻¹, h6]; ring

/-- Along the oscillating levels the normal probability alternates between two different values. -/
lemma criticalValue_oscLevel (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) (hn : 1 ≤ n) :
    criticalValue d q n (oscLevel d q n) =
      normalCdf ((-1) ^ n * (klBin q d / 2 / critScale d q 1)) := by
  have h5 : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hs := critScale_pos h0 hdq h1 le_rfl
  rw [criticalValue_eq, critScale_eq d q n, oscLevel, Real.log_exp]
  congr 1
  field_simp
  ring

lemma normalCdf_strictMono : StrictMono normalCdf := by
  intro x y hxy
  have hpos : 0 < (gaussianReal 0 1).real (Set.Ioc x y) := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    refine ⟨?_, measure_lt_top _ _⟩
    rw [pos_iff_ne_zero]
    intro h
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h
    rw [Real.volume_Ioc] at h2
    simp at h2
    linarith
  have e : normalCdf y - normalCdf x = (gaussianReal 0 1).real (Set.Ioc x y) := by
    rw [normalCdf, normalCdf, cdf_eq_real, cdf_eq_real, ← Set.Iic_sdiff_Iic,
      measureReal_sdiff (Set.Iic_subset_Iic.2 hxy.le) measurableSet_Iic]
  linarith

/-- A sequence that is asymptotic to the normal probabilities along the oscillating levels has no
limit. -/
lemma not_tendsto_of_oscLevel (h0 : 0 < d) (hdq : d < q) (h1 : q < 1) {V : ℕ → ℝ}
    (hV : Tendsto (fun n => V n - criticalValue d q n (oscLevel d q n)) atTop (𝓝 0)) :
    ¬ ∃ l : ℝ, Tendsto V atTop (𝓝 l) := by
  rintro ⟨l, hl⟩
  have hD : 0 < klBin q d := klBin_pos h0 (hdq.trans h1) (h0.trans hdq).le h1.le hdq.ne'
  have hs := critScale_pos h0 hdq h1 le_rfl
  set y := klBin q d / 2 / critScale d q 1 with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hc : Tendsto (fun n => criticalValue d q n (oscLevel d q n)) atTop (𝓝 l) := by
    have := hl.sub hV
    simpa using this
  have hev : Tendsto (fun n : ℕ => 2 * (n + 1)) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have hod : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by simp only [id]; omega) tendsto_id
  have e1 : Tendsto (fun _ : ℕ => normalCdf y) atTop (𝓝 l) := by
    refine (hc.comp hev).congr fun n => ?_
    rw [Function.comp, criticalValue_oscLevel h0 hdq h1 (by omega), pow_mul, ← hy]; simp
  have e2 : Tendsto (fun _ : ℕ => normalCdf (-y)) atTop (𝓝 l) := by
    refine (hc.comp hod).congr fun n => ?_
    rw [Function.comp, criticalValue_oscLevel h0 hdq h1 (by omega), pow_succ, pow_mul, ← hy]; simp
  have e3 := tendsto_nhds_unique tendsto_const_nhds e1
  have e4 := tendsto_nhds_unique tendsto_const_nhds e2
  have := normalCdf_strictMono (show -y < y by linarith)
  linarith

end

end OnePriceHistoryVersusEveryRisk
