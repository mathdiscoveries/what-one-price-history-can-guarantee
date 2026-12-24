/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Basic
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# A sharp ratio bound for binomial coefficients

For `c_j = √(2π) (j + 1/2) ^ (j + 1/2) e ^ (-j - 1/2) / j!` we show that the increments of `log c_j`
do not decrease and that `c_j` is nonincreasing with limit `1`, and we deduce a bound for
`(m choose l) / (n + m choose k + l)`. The file works with logarithms and leaves out the constant `log √(2π)`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.LongHorizon

open MeasureTheory Filter Topology

noncomputable section

/-- `log c_j - log √(2π)`. -/
def logC (j : ℕ) : ℝ :=
  ((j : ℝ) + 1 / 2) * Real.log (j + 1 / 2) - (j + 1 / 2) - Real.log (j.factorial : ℝ)

/-- The increment of `logC` as a function of a real argument. -/
def incr (x : ℝ) : ℝ :=
  (x + 3 / 2) * Real.log (x + 3 / 2) - (x + 1 / 2) * Real.log (x + 1 / 2) - 1 - Real.log (x + 1)

lemma logC_succ (j : ℕ) : logC (j + 1) - logC j = incr j := by
  have h1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h2 : (0 : ℝ) < (j.factorial : ℝ) := by positivity
  have e : (j : ℝ) + 1 + 1 / 2 = j + 3 / 2 := by ring
  simp only [logC, incr, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  rw [Real.log_mul h1.ne' h2.ne', e]
  ring

/-- The increments of `log c_j` do not decrease: `c_j` is log-convex. -/
lemma monotoneOn_incr : MonotoneOn incr (Set.Ici 0) := by
  have hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt incr
      (Real.log (x + 3 / 2) - Real.log (x + 1 / 2) - 1 / (x + 1)) x := by
    intro x hx
    have a1 : HasDerivAt (fun x : ℝ => x + 3 / 2) 1 x := (hasDerivAt_id x).add_const _
    have a2 : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 x := (hasDerivAt_id x).add_const _
    have a3 : HasDerivAt (fun x : ℝ => x + 1) 1 x := (hasDerivAt_id x).add_const _
    have h := (((a1.mul (a1.log (by positivity))).sub (a2.mul (a2.log (by positivity)))).sub_const
      1).sub (a3.log (by positivity))
    refine (h.congr_deriv ?_)
    have : x + 3 / 2 ≠ 0 := by positivity
    have : x + 1 / 2 ≠ 0 := by positivity
    field_simp
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ici] at hx
    exact (hd x (le_of_lt hx)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hd x hx0.le).deriv]
    have h := Real.le_log_one_add_of_nonneg (x := 1 / (x + 1 / 2)) (by positivity)
    have e1 : 1 + 1 / (x + 1 / 2) = (x + 3 / 2) / (x + 1 / 2) := by field_simp; ring
    have e2 : 2 * (1 / (x + 1 / 2)) / (1 / (x + 1 / 2) + 2) = 1 / (x + 1) := by field_simp; ring
    rw [e1, e2, Real.log_div (by positivity) (by positivity)] at h
    linarith

/-- Stirling's formula: `c_j → 1`. -/
lemma tendsto_logC : Tendsto logC atTop (𝓝 (-(Real.log (2 * Real.pi) / 2))) := by
  have hs : Tendsto (fun n => Real.log (Stirling.stirlingSeq n)) atTop (𝓝 (Real.log √Real.pi)) :=
    (Stirling.tendsto_stirlingSeq_sqrt_pi).log (by positivity)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (1 + (1 / 2) / n)) atTop (𝓝 (1 / 2)) :=
    (Real.tendsto_mul_log_one_add_div_atTop (1 / 2)).comp tendsto_natCast_atTop_atTop
  have h0 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun n : ℕ => Real.log (1 + (1 / 2 : ℝ) / n)) atTop (𝓝 0) := by
    have := (h0.const_add 1).log (by norm_num)
    simpa using this
  have h3 := ((h1.add (h2.const_mul (1 / 2))).sub_const (1 / 2 + Real.log 2 / 2)).sub hs
  have hlim : (1 / 2 : ℝ) + 1 / 2 * 0 - (1 / 2 + Real.log 2 / 2) - Real.log √Real.pi =
      -(Real.log (2 * Real.pi) / 2) := by
    rw [Real.log_sqrt Real.pi_pos.le, Real.log_mul two_ne_zero Real.pi_pos.ne']; ring
  rw [hlim] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (1 : ℝ) + 1 / 2 / n = (n + 1 / 2) / n := by field_simp
  rw [Stirling.log_stirlingSeq_formula, e, Real.log_div (by positivity) hn0.ne',
    Real.log_div hn0.ne' (Real.exp_pos 1).ne', Real.log_exp, Real.log_mul two_ne_zero hn0.ne', logC]
  ring

lemma incr_nonpos (j : ℕ) : incr j ≤ 0 := by
  have h : Tendsto (fun n : ℕ => logC (n + 1) - logC n) atTop (𝓝 0) := by
    simpa using ((tendsto_add_atTop_iff_nat 1).2 tendsto_logC).sub tendsto_logC
  refine ge_of_tendsto h ?_
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [logC_succ]
  exact monotoneOn_incr (by simp) (by simp) (by exact_mod_cast hn)

/-- The sequence `c_j` is nonincreasing. -/
lemma antitone_logC : Antitone logC :=
  antitone_nat_of_succ_le fun j => by linarith [logC_succ j, incr_nonpos j]

/-- `c_j ≥ 1`. -/
lemma le_logC (j : ℕ) : -(Real.log (2 * Real.pi) / 2) ≤ logC j :=
  antitone_logC.le_of_tendsto tendsto_logC j

/-- `c_l c_{m-l} ≤ c_0 c_m`, by log-convexity. -/
lemma logC_add_le (l r : ℕ) : logC l + logC r ≤ logC 0 + logC (l + r) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 := logC_succ l
    have h2 := logC_succ (l + r)
    have h3 : incr l ≤ incr ((l + r : ℕ) : ℝ) :=
      monotoneOn_incr (by simp) (by simp; positivity) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r])
    have e : l + 1 + r = l + r + 1 := by ring
    rw [e]
    linarith

/-- `log ψ(r)`, where `ψ(r) = E_r / c_r` and
`E_r = √(2π/r) (r + 1) ^ (r + 1) e ^ (-r - 1) / r!`. -/
def logPsi (r : ℝ) : ℝ :=
  (r + 1) * Real.log (r + 1) - (r + 1 / 2) * Real.log (r + 1 / 2) - Real.log r / 2 - 1 / 2

/-- The function `ψ` is nonincreasing on the positive reals. -/
lemma antitoneOn_logPsi : AntitoneOn logPsi (Set.Ioi 0) := by
  have hd : ∀ x : ℝ, 0 < x → HasDerivAt logPsi
      (Real.log (x + 1) - Real.log (x + 1 / 2) - 1 / (2 * x)) x := by
    intro x hx
    have a1 : HasDerivAt (fun x : ℝ => x + 1) 1 x := (hasDerivAt_id x).add_const _
    have a2 : HasDerivAt (fun x : ℝ => x + 1 / 2) 1 x := (hasDerivAt_id x).add_const _
    have h := (((a1.mul (a1.log (by positivity))).sub (a2.mul (a2.log (by positivity)))).sub
      ((Real.hasDerivAt_log hx.ne').div_const 2)).sub_const (1 / 2)
    refine (h.congr_deriv ?_)
    have : x + 1 ≠ 0 := by positivity
    have : x + 1 / 2 ≠ 0 := by positivity
    field_simp
    ring
  refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (fun x hx => ?_) fun x hx => ?_
  · rw [interior_Ioi] at hx
    exact (hd x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ioi] at hx
    have hx0 : (0 : ℝ) < x := hx
    rw [(hd x hx0).deriv]
    have h := Real.log_le_sub_one_of_pos (x := (x + 1) / (x + 1 / 2)) (by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h
    have e : (x + 1) / (x + 1 / 2) - 1 = 1 / (2 * x + 1) := by field_simp; ring
    have h2 : 1 / (2 * x + 1) ≤ 1 / (2 * x) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith

/-- The logarithm of `(r choose j) w ^ (j + 1/2) (1 - w) ^ (r - j + 1/2)` at its maximizer
`w = (j + 1/2) / (r + 1)`, where `r = j + s`. -/
lemma log_choose_eq (j s : ℕ) :
    Real.log ((j + s).choose j : ℝ) + ((j : ℝ) + 1 / 2) * Real.log ((j + 1 / 2) / (j + s + 1)) +
        ((s : ℝ) + 1 / 2) * Real.log ((s + 1 / 2) / (j + s + 1)) =
      Real.log ((j + s).factorial : ℝ) + (j + s + 1) - (j + s + 1) * Real.log (j + s + 1) +
        logC j + logC s := by
  have h : ((j + s).choose j : ℝ) = (j + s).factorial / (j.factorial * s.factorial) := by
    rw [Nat.cast_add_choose]
  have hj : (0 : ℝ) < j.factorial := by positivity
  have hs : (0 : ℝ) < s.factorial := by positivity
  have hr : (0 : ℝ) < (j + s).factorial := by positivity
  rw [h, Real.log_div hr.ne' (by positivity), Real.log_mul hj.ne' hs.ne',
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    logC, logC]
  ring

/-- `log r! + (r + 1) - (r + 1) log (r + 1) + log c_r - log √(2π) = -log ψ(r) - (log r) / 2`. -/
lemma log_factorial_add_logC (r : ℕ) :
    Real.log (r.factorial : ℝ) + (r + 1) - (r + 1) * Real.log (r + 1) + logC r =
      -logPsi r - Real.log r / 2 := by
  rw [logC, logPsi]; ring

/-- The weighted Gibbs inequality behind the maximum over `w`. -/
lemma mul_log_add_le {a b w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) (hw0 : 0 < w)
    (hw1 : w < 1) :
    a * Real.log w + b * Real.log (1 - w) ≤
      a * Real.log (a / (a + b)) + b * Real.log (b / (a + b)) := by
  have key : ∀ {c v : ℝ}, 0 ≤ c → 0 < v →
      c * Real.log v ≤ c * Real.log (c / (a + b)) + ((a + b) * v - c) := by
    intro c v hc hv
    rcases hc.eq_or_lt with rfl | hc
    · simp; positivity
    have h := Real.log_le_sub_one_of_pos (x := v / (c / (a + b))) (by positivity)
    rw [Real.log_div hv.ne' (by positivity)] at h
    have h2 := mul_le_mul_of_nonneg_left h hc.le
    have e : c * (v / (c / (a + b)) - 1) = (a + b) * v - c := by field_simp
    rw [e] at h2
    linarith
  have h1 := key ha hw0
  have h2 := key hb (sub_pos.2 hw1)
  nlinarith

/-- **The sharp comparison of binomial coefficients** in logarithmic form. For `m = l + t ≥ 1`,
`k + s = n` and every split, `(m choose l) / (n + m choose k + l)` is at most
`√(π/e) √((n + m)/m) (k/n) ^ k (s/n) ^ s`. -/
lemma log_choose_sub_le (k s l t : ℕ) (hm : 1 ≤ l + t) :
    Real.log ((l + t).choose l : ℝ) - Real.log ((k + l + (s + t)).choose (k + l) : ℝ) ≤
      (Real.log Real.pi - 1) / 2 + (Real.log ((k : ℝ) + l + (s + t)) - Real.log ((l : ℝ) + t)) / 2 +
        ((k : ℝ) * Real.log (k / (k + s)) + s * Real.log (s / (k + s))) := by
  set w : ℝ := ((k + l : ℕ) + 1 / 2 : ℝ) / ((k + l : ℕ) + (s + t : ℕ) + 1) with hw
  have hw1' : 1 - w = ((s + t : ℕ) + 1 / 2 : ℝ) / ((k + l : ℕ) + (s + t : ℕ) + 1) := by
    rw [hw]; field_simp; ring
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by
    have : 0 < 1 - w := by rw [hw1']; positivity
    linarith
  have hN := log_choose_eq (k + l) (s + t)
  rw [← hw, ← hw1'] at hN
  have hM := log_choose_eq l t
  have hmax := mul_log_add_le (a := (l : ℝ) + 1 / 2) (b := (t : ℝ) + 1 / 2) (by positivity)
    (by positivity) (by positivity) hw0 hw1
  have e1 : (l : ℝ) + 1 / 2 + (t + 1 / 2) = l + t + 1 := by ring
  rw [e1] at hmax
  have hfit : (k : ℝ) * Real.log w + s * Real.log (1 - w) ≤
      k * Real.log (k / (k + s)) + s * Real.log (s / (k + s)) := by
    rcases Nat.eq_zero_or_pos (k + s) with h | h
    · obtain ⟨rfl, rfl⟩ : k = 0 ∧ s = 0 := by omega
      simp
    · exact mul_log_add_le (by positivity) (by positivity) (by exact_mod_cast h) hw0 hw1
  have hc1 := logC_add_le l t
  have hc2 : logC (k + l + (s + t)) ≤ logC (k + l) := antitone_logC (by omega)
  have hc3 := le_logC (s + t)
  have hf1 := log_factorial_add_logC (l + t)
  have hf2 := log_factorial_add_logC (k + l + (s + t))
  have hpsi : logPsi ((k + l + (s + t) : ℕ) : ℝ) ≤ logPsi ((l + t : ℕ) : ℝ) :=
    antitoneOn_logPsi (by simp only [Set.mem_Ioi]; exact_mod_cast (by omega : 0 < l + t))
      (by simp only [Set.mem_Ioi]; exact_mod_cast (by omega : 0 < k + l + (s + t)))
      (by exact_mod_cast (by omega : l + t ≤ k + l + (s + t)))
  have h0 : logC 0 = -(Real.log 2 / 2) - 1 / 2 := by
    rw [logC]
    have : Real.log ((0 : ℕ) + 1 / 2 : ℝ) = -Real.log 2 := by
      rw [← Real.log_inv]; norm_num
    rw [this]; simp; ring
  have hpi : Real.log (2 * Real.pi) = Real.log 2 + Real.log Real.pi :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  push_cast at hN hM hf1 hf2 hpsi
  linarith

end

end OnePriceHistoryVersusEveryRisk.LongHorizon
