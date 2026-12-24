/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Moments

/-!
# Tangent lines of the binary entropy and the threshold function

The tangent line of `h` at `v` is `x ↦ L(v) + h'(v) x` with `L(v) = -log(1 - v)`. These lines give the
dual certificates of the explicit formulas. The threshold function `τ` compares their values at `d`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk

open MeasureTheory Filter Topology
open scoped ENNReal BoundedContinuousFunction

noncomputable section

/-- The slope `h'(v) = log(1 - v) - log v` of the binary entropy. -/
def entropySlope (v : ℝ) : ℝ := Real.log (1 - v) - Real.log v

/-- The function `L(v) = -log(1 - v)`, the intercept at `0` of the tangent of `h` at `v`. -/
def intercept (v : ℝ) : ℝ := -Real.log (1 - v)

lemma intercept_pos {v : ℝ} (h0 : 0 < v) (h1 : v < 1) : 0 < intercept v := by
  have := Real.log_neg (by linarith : 0 < 1 - v) (by linarith)
  unfold intercept; linarith

/-- `h(v) = L(v) + h'(v) v`. -/
lemma binEntropy_eq_intercept (v : ℝ) : Real.binEntropy v = intercept v + entropySlope v * v := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, entropySlope, intercept]
  simp only [Real.negMulLog]; ring

/-- On `[0,1]` the graph of `h` lies on or below its tangent at `v ∈ (0,1)`. -/
lemma binEntropy_le_tangent {v x : ℝ} (h0 : 0 < v) (h1 : v < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.binEntropy x ≤ intercept v + entropySlope v * x := by
  have h := klBin_nonneg h0 h1 hx0 hx1
  rw [klBin_eq h0 h1 hx0 hx1] at h
  unfold intercept entropySlope; linarith

/-- On `[0,1]`, away from the point of contact, the graph of `h` lies strictly below its tangent. -/
lemma binEntropy_lt_tangent {v x : ℝ} (h0 : 0 < v) (h1 : v < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ v) : Real.binEntropy x < intercept v + entropySlope v * x := by
  have h := klBin_pos h0 h1 hx0 hx1 hne
  rw [klBin_eq h0 h1 hx0 hx1] at h
  unfold intercept entropySlope; linarith

lemma entropySlope_lt {v d : ℝ} (h0 : 0 < d) (hv : d < v) (h1 : v < 1) : entropySlope v < entropySlope d := by
  have e1 := Real.log_lt_log (by linarith : 0 < 1 - v) (by linarith : 1 - v < 1 - d)
  have e2 := Real.log_lt_log h0 hv
  unfold entropySlope; linarith

/-- For `0 < d ≤ v < 1` the function `h(x) - h'(v) x` on `[0,d]` is largest at `d`. -/
lemma gap_le {v d x : ℝ} (h0 : 0 < d) (hv : d ≤ v) (h1 : v < 1) (hx0 : 0 ≤ x) (hx1 : x ≤ d) :
    Real.binEntropy x - entropySlope v * x ≤ Real.binEntropy d - entropySlope v * d := by
  have hd1 : d < 1 := by linarith
  have h := binEntropy_le_tangent h0 hd1 hx0 (by linarith)
  have e := binEntropy_eq_intercept d
  have hs : entropySlope v ≤ entropySlope d := by
    rcases hv.eq_or_lt with rfl | hv
    · exact le_rfl
    · exact (entropySlope_lt h0 hv h1).le
  nlinarith

/-- For `0 < d < v < 1` and `0 ≤ x < d` the inequality of `gap_le` is strict. -/
lemma gap_lt {v d x : ℝ} (h0 : 0 < d) (hv : d < v) (h1 : v < 1) (hx0 : 0 ≤ x) (hx1 : x < d) :
    Real.binEntropy x - entropySlope v * x < Real.binEntropy d - entropySlope v * d := by
  have hd1 : d < 1 := by linarith
  have h := binEntropy_le_tangent h0 hd1 hx0 (by linarith)
  have e := binEntropy_eq_intercept d
  have hs := entropySlope_lt h0 hv h1
  nlinarith

/-- The ratio `h(x)/x` decreases strictly on `(0,1]`. -/
lemma ratio_lt {x y : ℝ} (hy0 : 0 < y) (hyx : y < x) (hx1 : x ≤ 1) :
    Real.binEntropy x / x < Real.binEntropy y / y := by
  have hx0 : 0 < x := hy0.trans hyx
  have h := Real.strictConcave_binEntropy.2 (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp)
    (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx0.le, hx1⟩) hx0.ne
    (sub_pos.2 ((div_lt_one hx0).2 hyx)) (div_pos hy0 hx0) (by ring)
  have e : (1 - y / x) • (0 : ℝ) + (y / x) • x = y := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at h
  simp only [smul_eq_mul, Real.binEntropy_zero, mul_zero, zero_add] at h
  rw [lt_div_iff₀ hy0]
  calc Real.binEntropy x / x * y = y / x * Real.binEntropy x := by ring
    _ < _ := h

lemma tau_eq {d : ℝ} (v : ℝ) : tau d v = (Real.binEntropy d - entropySlope v * d) / intercept v := by
  unfold tau entropySlope intercept; ring

lemma gap_eq_tau {d v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    Real.binEntropy d - entropySlope v * d = tau d v * intercept v := by
  rw [tau_eq, div_mul_cancel₀ _ (intercept_pos h0 h1).ne']

lemma tau_split {d v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    tau d v = d + (Real.binEntropy d + d * Real.log v) / -Real.log (1 - v) := by
  have h := (intercept_pos h0 h1).ne'
  rw [tau_eq]
  unfold intercept entropySlope at *
  have h' : Real.log (1 - v) ≠ 0 := by simpa using h
  field_simp
  ring

lemma tau_self' {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : tau d d = 1 := by
  rw [tau_eq, binEntropy_eq_intercept d, add_sub_cancel_right,
    div_self (intercept_pos h0 h1).ne']

lemma continuousOn_tau {d : ℝ} (h0 : 0 < d) : ContinuousOn (tau d) (Set.Ico d 1) := by
  unfold tau
  refine ContinuousOn.div ?_ ?_ fun v hv => ?_
  · refine continuousOn_const.sub (continuousOn_const.mul (ContinuousOn.sub ?_ ?_))
    · exact ContinuousOn.log (by fun_prop) fun v hv => by linarith [hv.2]
    · exact ContinuousOn.log (by fun_prop) fun v hv => by linarith [hv.1]
  · exact (ContinuousOn.log (by fun_prop) fun v hv => by linarith [hv.2]).neg
  · exact (intercept_pos (h0.trans_le hv.1) hv.2).ne'

lemma hasDerivAt_intercept {v : ℝ} (h1 : v < 1) : HasDerivAt intercept (1 / (1 - v)) v := by
  have := (((hasDerivAt_id v).const_sub 1).log (by simp only [id]; linarith)).neg
  refine this.congr_deriv ?_
  simp only [id]; ring

lemma hasDerivAt_entropySlope {v : ℝ} (h0 : 0 < v) (h1 : v < 1) :
    HasDerivAt entropySlope (-1 / (1 - v) - 1 / v) v := by
  have := (((hasDerivAt_id v).const_sub 1).log (by simp only [id]; linarith)).sub
    (Real.hasDerivAt_log h0.ne')
  refine this.congr_deriv ?_
  simp only [id]; ring

/-- For `0 < d < v < 1`, `d (1 - v) L(v) / v < h(d) + d log v`. This is the sign of the derivative
of `τ` at `v`. -/
lemma deriv_sign {d v : ℝ} (h0 : 0 < d) (hv : d < v) (h1 : v < 1) :
    d * ((1 - v) * intercept v) / v < Real.binEntropy d + d * Real.log v := by
  let G : ℝ → ℝ := fun v => d * ((1 - v) * intercept v) / v - (Real.binEntropy d + d * Real.log v)
  have hder : ∀ x, 0 < x → x < 1 → HasDerivAt G (-(d * intercept x) / x ^ 2) x := by
    intro x hx0 hx1
    have h := ((((((hasDerivAt_id x).const_sub 1).mul (hasDerivAt_intercept hx1)).const_mul d).div
      (hasDerivAt_id x) hx0.ne').sub
        (((Real.hasDerivAt_log hx0.ne').const_mul d).const_add (Real.binEntropy d)))
    refine h.congr_deriv ?_
    have : 1 - x ≠ 0 := by linarith
    simp only [id, Pi.mul_apply]
    field_simp
    ring
  have hanti : StrictAntiOn G (Set.Ico d 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico d 1) (fun x hx =>
      (hder x (h0.trans_le hx.1) hx.2).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ico] at hx
    have hx0 := h0.trans hx.1
    rw [(hder x hx0 hx.2).deriv]
    have := intercept_pos hx0 hx.2
    exact div_neg_of_neg_of_pos (by nlinarith) (by positivity)
  have h := hanti ⟨le_rfl, hv.trans h1⟩ ⟨hv.le, h1⟩ hv
  have hd : G d = 0 := by
    simp only [G]
    rw [binEntropy_eq_intercept d, mul_div_assoc, mul_div_assoc']
    rw [mul_div_cancel_left₀ _ h0.ne']
    unfold intercept entropySlope; ring
  rw [hd] at h
  simp only [G] at h
  linarith

lemma strictAntiOn_tau {d : ℝ} (h0 : 0 < d) : StrictAntiOn (tau d) (Set.Ico d 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico d 1) (continuousOn_tau h0) fun v hv => ?_
  rw [interior_Ico] at hv
  have hv0 := h0.trans hv.1
  have hL := intercept_pos hv0 hv.2
  have h : HasDerivAt (tau d) (((-1 * (-1 / (1 - v) - 1 / v) * d) * intercept v -
      (Real.binEntropy d - entropySlope v * d) * (1 / (1 - v))) / intercept v ^ 2) v := by
    have h2 := (((hasDerivAt_entropySlope hv0 hv.2).mul_const d).const_sub (Real.binEntropy d)).div
      (hasDerivAt_intercept hv.2) hL.ne'
    have e : tau d = fun v => (Real.binEntropy d - entropySlope v * d) / intercept v := funext tau_eq
    rw [e]
    refine h2.congr_deriv ?_
    ring
  rw [h.deriv]
  refine div_neg_of_neg_of_pos ?_ (by positivity)
  have hs := deriv_sign h0 hv.1 hv.2
  have h1v : 0 < 1 - v := by linarith [hv.2]
  have e : (-1 * (-1 / (1 - v) - 1 / v) * d) * intercept v -
      (Real.binEntropy d - entropySlope v * d) * (1 / (1 - v)) =
      (d * ((1 - v) * intercept v) / v - (Real.binEntropy d + d * Real.log v)) / (1 - v) := by
    unfold entropySlope intercept
    field_simp
    ring
  rw [e]
  exact div_neg_of_neg_of_pos (by linarith) h1v

lemma tendsto_tau {d : ℝ} (h0 : 0 < d) (h1 : d < 1) : Tendsto (tau d) (𝓝[<] 1) (𝓝 d) := by
  have hL : Tendsto (fun v : ℝ => -Real.log (1 - v)) (𝓝[<] 1) atTop := by
    refine tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp ?_)
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 (1 - 1)) :=
        (continuous_const.sub continuous_id).tendsto _
      rw [sub_self] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with v hv
      exact sub_pos.2 hv
  have hN : Tendsto (fun v : ℝ => Real.binEntropy d + d * Real.log v) (𝓝[<] 1)
      (𝓝 (Real.binEntropy d + d * Real.log 1)) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact ((Real.continuousAt_log one_ne_zero).tendsto.const_mul d).const_add _
  have h := (hN.div_atTop hL).const_add d
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT h1] with v hv
  exact (tau_split (h0.trans hv.1) hv.2).symm

/-- `τ > d` on `[d,1)`. -/
lemma lt_tau {d v : ℝ} (h0 : 0 < d) (hv : d ≤ v) (h1 : v < 1) : d < tau d v := by
  have hv0 := h0.trans_le hv
  have hd1 := hv.trans_lt h1
  rw [tau_split hv0 h1]
  have hL := intercept_pos hv0 h1
  have h2 := Real.log_le_log h0 hv
  have h3 : 0 < Real.binEntropy d + d * Real.log d := by
    have h4 := intercept_pos h0 hd1
    have e : Real.binEntropy d + d * Real.log d = (1 - d) * intercept d := by
      rw [binEntropy_eq_intercept d]; unfold intercept entropySlope; ring
    rw [e]; exact mul_pos (by linarith) h4
  have h5 : 0 < Real.binEntropy d + d * Real.log v := by nlinarith
  have := div_pos h5 hL
  unfold intercept at this
  linarith

/-- The threshold lemma: the formula, continuity, strict decrease and end values of `τ` on `[d,1)`,
and the unique solution in `(d,1)` of `τ(v) = α` for `d < α < 1`. -/
theorem threshold_function_proof (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) :
    (∀ v, d ≤ v → v < 1 →
      tau d v = d + (Real.binEntropy d + d * Real.log v) / -Real.log (1 - v)) ∧
    ContinuousOn (tau d) (Set.Ico d 1) ∧ StrictAntiOn (tau d) (Set.Ico d 1) ∧ tau d d = 1 ∧
    Tendsto (tau d) (𝓝[<] 1) (𝓝 d) ∧
    ∀ α, d < α → α < 1 → ∃! v, d < v ∧ v < 1 ∧ tau d v = α := by
  refine ⟨fun v hv hv1 => tau_split (hd0.trans_le hv) hv1, continuousOn_tau hd0, strictAntiOn_tau hd0,
    tau_self' hd0 hd1, tendsto_tau hd0 hd1, fun α hα hα1 => ?_⟩
  have hev := (tendsto_tau hd0 hd1).eventually (gt_mem_nhds hα)
  obtain ⟨b, hb, hbd⟩ := (hev.and (Ioo_mem_nhdsLT hd1)).exists
  obtain ⟨v, hv, hvα⟩ := intermediate_value_Icc' hbd.1.le
    ((continuousOn_tau hd0).mono fun x hx => ⟨hx.1, hx.2.trans_lt hbd.2⟩)
    (show α ∈ Set.Icc (tau d b) (tau d d) from ⟨hb.le, by rw [tau_self' hd0 hd1]; exact hα1.le⟩)
  have hvd : d < v := by
    refine lt_of_le_of_ne hv.1 ?_
    rintro rfl
    rw [tau_self' hd0 hd1] at hvα
    exact hα1.ne hvα.symm
  refine ⟨v, ⟨hvd, hv.2.trans_lt hbd.2, hvα⟩, ?_⟩
  rintro w ⟨hw0, hw1, hw⟩
  exact (strictAntiOn_tau hd0).injOn ⟨hw0.le, hw1⟩ ⟨hvd.le, hv.2.trans_lt hbd.2⟩ (hw.trans hvα.symm)

end

end OnePriceHistoryVersusEveryRisk
