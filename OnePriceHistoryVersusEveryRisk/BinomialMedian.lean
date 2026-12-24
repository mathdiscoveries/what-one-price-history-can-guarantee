/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import OnePriceHistoryVersusEveryRisk.Likelihood
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The binomial median at an integer mean

For `0 < d < 1` and a count `k ≥ n d` the binomial distribution function satisfies
`P(Bin(n,d) ≤ k) ≥ 1/2`. The distribution function is nonincreasing in `d`, so it is enough to treat
`d = k/n`. If `k ≤ n/2` we compare the derivatives at `k/n + y` and `k/n - y`. If `k ≥ n/2` we compare
the masses at `k + j` and `k + 1 - j` for `1 ≤ j ≤ n - k`.
-/

@[expose] public section

namespace OnePriceHistoryVersusEveryRisk.LongHorizon

open MeasureTheory Filter Topology

noncomputable section

/-- The binomial mass `b_{n,j}(d)`. -/
def binMass (d : ℝ) (n j : ℕ) : ℝ := (n.choose j : ℝ) * d ^ j * (1 - d) ^ (n - j)

lemma lowerTail_eq (d : ℝ) (n k : ℕ) :
    lowerTail d n k = ∑ j ∈ Finset.range (k + 1), binMass d n j := rfl

lemma lowerTail_succ (d : ℝ) (n k : ℕ) :
    lowerTail d n (k + 1) = lowerTail d n k + binMass d n (k + 1) := by
  rw [lowerTail_eq, Finset.sum_range_succ, ← lowerTail_eq]

lemma binMass_nonneg {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) (n j : ℕ) : 0 ≤ binMass d n j :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg h0 _)) (pow_nonneg (by linarith) _)

lemma sum_binMass (d : ℝ) (n : ℕ) : ∑ j ∈ Finset.range (n + 1), binMass d n j = 1 := by
  have h := add_pow d (1 - d) n
  rw [add_sub_cancel, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by rw [binMass]; ring

lemma lowerTail_self (d : ℝ) {n k : ℕ} (h : n ≤ k) : lowerTail d n k = 1 := by
  rw [lowerTail_eq, ← sum_binMass d n]
  symm
  refine Finset.sum_subset (Finset.range_subset_range.2 (by omega)) fun j _ hj => ?_
  rw [Finset.mem_range, not_lt] at hj
  simp [binMass, Nat.choose_eq_zero_of_lt (show n < j by omega)]

/-- The derivative in `d` of the binomial distribution function `P(Bin(k+s+1,d) ≤ k)`. -/
lemma hasDerivAt_lowerTail (s k : ℕ) (d : ℝ) :
    HasDerivAt (fun d => lowerTail d (k + s + 1) k)
      (-(((k + s + 1).choose k : ℝ) * (s + 1) * (d ^ k * (1 - d) ^ s))) d := by
  have hb : HasDerivAt (fun d : ℝ => 1 - d) (-1) d := by
    simpa using (hasDerivAt_id d).const_sub 1
  induction k generalizing s with
  | zero =>
    have h := hb.pow (s + 1)
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp
    · simp [lowerTail]
  | succ k ih =>
    have e : k + 1 + s + 1 = k + (s + 1) + 1 := by ring
    have h1 := ih (s + 1)
    rw [e]
    have hc : ((k + (s + 1) + 1).choose (k + 1) : ℝ) * (k + 1) =
        ((k + (s + 1) + 1).choose k : ℝ) * (s + 2) := by
      have := Nat.choose_succ_right_eq (k + (s + 1) + 1) k
      have e2 : k + (s + 1) + 1 - k = s + 2 := by omega
      rw [e2] at this
      exact_mod_cast this
    have h2 := (((hasDerivAt_id d).pow (k + 1)).mul (hb.pow (s + 1))).const_mul
      ((k + (s + 1) + 1).choose (k + 1) : ℝ)
    refine ((h1.add h2).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => ?_)
    · simp only [id, Nat.add_sub_cancel, Pi.pow_apply]
      push_cast
      linear_combination (d ^ k * (1 - d) ^ (s + 1)) * hc
    · have e3 : k + (s + 1) + 1 - (k + 1) = s + 1 := by omega
      simp only [lowerTail_succ, binMass, e3, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id]
      ring

/-- The binomial distribution function is nonincreasing in `d ∈ [0,1]`. -/
lemma antitoneOn_lowerTail (n k : ℕ) : AntitoneOn (fun d => lowerTail d n k) (Set.Icc 0 1) := by
  rcases Nat.lt_or_ge k n with h | h
  · obtain ⟨s, rfl⟩ : ∃ s, n = k + s + 1 := ⟨n - k - 1, by omega⟩
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      (fun x _ => (hasDerivAt_lowerTail s k x).continuousAt.continuousWithinAt)
      (fun x _ => (hasDerivAt_lowerTail s k x).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_lowerTail s k x).deriv]
    have h1 : 0 ≤ x ^ k := pow_nonneg hx.1.le _
    have h2 : 0 ≤ (1 - x) ^ s := pow_nonneg (by linarith [hx.2]) _
    have : 0 ≤ ((k + s + 1).choose k : ℝ) * (s + 1) * (x ^ k * (1 - x) ^ s) := by positivity
    linarith
  · intro x _ y _ _
    simp [lowerTail_self _ h]

/-- For fixed `y ≥ 0`, the function `a ↦ a log ((a + y)/(a - y))` is nonincreasing on `a > y`. -/
lemma mul_log_ratio_le {a b y : ℝ} (hy : 0 ≤ y) (hya : y < a) (hab : a ≤ b) :
    b * (Real.log (b + y) - Real.log (b - y)) ≤ a * (Real.log (a + y) - Real.log (a - y)) := by
  have key : ∀ c : ℝ, y < c → HasSum
      (fun k : ℕ => c * (2 * (1 / (2 * k + 1)) * (y / c) ^ (2 * k + 1)))
      (c * (Real.log (c + y) - Real.log (c - y))) := by
    intro c hc
    have hc0 : 0 < c := by linarith
    have h1 : |y / c| < 1 := by
      rw [abs_of_nonneg (by positivity), div_lt_one hc0]; exact hc
    have h := (Real.hasSum_log_sub_log_of_abs_lt_one h1).mul_left c
    convert h using 2
    have e1 : 1 + y / c = (c + y) / c := by field_simp
    have e2 : 1 - y / c = (c - y) / c := by field_simp
    rw [e1, e2, Real.log_div (by linarith) hc0.ne', Real.log_div (by linarith) hc0.ne']
    ring
  refine hasSum_le (fun k => ?_) (key b (by linarith)) (key a hya)
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have e : ∀ c : ℝ, 0 < c → c * (2 * (1 / (2 * (k : ℝ) + 1)) * (y / c) ^ (2 * k + 1)) =
      2 * (1 / (2 * (k : ℝ) + 1)) * (y * (y / c) ^ (2 * k)) := by
    intro c hc
    rw [pow_succ]; field_simp
  rw [e a ha0, e b hb0]
  gcongr

/-- The case `k ≤ n - k` of the median bound at the integer mean. -/
lemma half_le_lowerTail_of_le (k s : ℕ) (hk : k ≤ s + 1) :
    1 / 2 ≤ lowerTail ((k : ℝ) / (k + s + 1 : ℕ)) (k + s + 1) k := by
  set n : ℕ := k + s + 1 with hn
  have hn0 : (0 : ℝ) < n := by rw [hn]; positivity
  set p : ℝ := (k : ℝ) / n with hp
  have hp0 : 0 ≤ p := by positivity
  have hp2 : p ≤ 1 / 2 := by
    rw [hp, div_le_div_iff₀ hn0 two_pos, hn]; push_cast
    have : (k : ℝ) ≤ s + 1 := by exact_mod_cast hk
    linarith
  have hkn : (k : ℝ) = n * p := by rw [hp]; field_simp
  have hsn : ((s : ℝ) + 1) = n * (1 - p) := by
    rw [mul_sub, ← hkn, hn]; push_cast; ring
  -- the absolute value of the derivative at `p + y` is at least that at `p - y`
  have hcmp : ∀ y, 0 < y → y < p →
      (p - y) ^ k * (1 - (p - y)) ^ s ≤ (p + y) ^ k * (1 - (p + y)) ^ s := by
    intro y hy hyp
    have a1 : 0 < p - y := by linarith
    have a2 : 0 < p + y := by linarith
    have a3 : 0 < 1 - (p + y) := by linarith
    have a4 : 0 < 1 - (p - y) := by linarith
    have h := mul_log_ratio_le hy.le hyp (show p ≤ 1 - p by linarith)
    have h' := mul_le_mul_of_nonneg_left h hn0.le
    have hlog : (k : ℝ) * Real.log (p - y) + ((s : ℝ) + 1) * Real.log (1 - (p - y)) ≤
        k * Real.log (p + y) + ((s : ℝ) + 1) * Real.log (1 - (p + y)) := by
      rw [hkn, hsn]
      have e1 : 1 - (p - y) = 1 - p + y := by ring
      have e2 : 1 - (p + y) = 1 - p - y := by ring
      rw [e1, e2]
      linarith
    have hmono := Real.log_le_log a3 (show 1 - (p + y) ≤ 1 - (p - y) by linarith)
    have hlog2 : (k : ℝ) * Real.log (p - y) + (s : ℝ) * Real.log (1 - (p - y)) ≤
        k * Real.log (p + y) + (s : ℝ) * Real.log (1 - (p + y)) := by linarith
    have h5 := Real.exp_le_exp.2 hlog2
    simpa only [Real.exp_add, Real.exp_nat_mul, Real.exp_log a1, Real.exp_log a2, Real.exp_log a3,
      Real.exp_log a4] using h5
  have hd : ∀ y : ℝ, HasDerivAt (fun y => lowerTail (p + y) n k + lowerTail (p - y) n k)
      (-((n.choose k : ℝ) * (s + 1) * ((p + y) ^ k * (1 - (p + y)) ^ s)) +
        ((n.choose k : ℝ) * (s + 1) * ((p - y) ^ k * (1 - (p - y)) ^ s))) y := by
    intro y
    have h1 := (hasDerivAt_lowerTail s k (p + y)).comp y ((hasDerivAt_id y).const_add p)
    have h2 := (hasDerivAt_lowerTail s k (p - y)).comp y ((hasDerivAt_id y).const_sub p)
    refine (h1.add h2).congr_deriv ?_
    simp only [hn]; ring
  have hanti : AntitoneOn (fun y => lowerTail (p + y) n k + lowerTail (p - y) n k) (Set.Icc 0 p) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 p)
      (fun y _ => (hd y).continuousAt.continuousWithinAt)
      (fun y _ => (hd y).differentiableAt.differentiableWithinAt) fun y hy => ?_
    rw [interior_Icc] at hy
    rw [(hd y).deriv]
    have := mul_le_mul_of_nonneg_left (hcmp y hy.1 hy.2)
      (show 0 ≤ (n.choose k : ℝ) * (s + 1) by positivity)
    linarith
  have h := hanti (Set.left_mem_Icc.2 hp0) (Set.right_mem_Icc.2 hp0) hp0
  simp only [add_zero, sub_zero, sub_self] at h
  have h0 : lowerTail 0 n k = 1 := by
    rw [lowerTail_eq, Finset.sum_eq_single 0]
    · simp [binMass]
    · intro j _ hj; simp [binMass, hj]
    · simp
  have h1 : 0 ≤ lowerTail (p + p) n k :=
    Finset.sum_nonneg fun j _ => binMass_nonneg (by linarith) (by linarith) n j
  linarith

/-- The case `k ≥ n - k` of the median bound at the integer mean, by comparing the mass at `k + j`
with the mass at `k + 1 - j` for `1 ≤ j ≤ n - k`. -/
lemma half_le_lowerTail_of_ge (k s : ℕ) (hs : 1 ≤ s) (hk : s ≤ k) :
    1 / 2 ≤ lowerTail ((k : ℝ) / (k + s : ℕ)) (k + s) k := by
  set n : ℕ := k + s with hn
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hn0 : (0 : ℝ) < n := by rw [hn]; push_cast; positivity
  set p : ℝ := (k : ℝ) / n with hp
  have hp0 : 0 < p := by positivity
  have hq : 1 - p = s / n := by rw [hp, hn]; push_cast; field_simp; ring
  have hq0 : 0 < 1 - p := by rw [hq]; positivity
  have hpq : p * s = (1 - p) * k := by rw [hq, hp]; ring
  have hpos : ∀ j, j ≤ n → 0 < binMass p n j := fun j hj => by
    have : (0 : ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj
    unfold binMass; positivity
  -- ratio of consecutive masses
  have hr : ∀ i, i < n → binMass p n (i + 1) * ((i + 1) * s) = binMass p n i * (((n : ℝ) - i) * k) := by
    intro i hi
    have h1 : (n.choose (i + 1) : ℝ) * (i + 1) = n.choose i * ((n : ℝ) - i) := by
      have := Nat.choose_succ_right_eq n i
      rw [← Nat.cast_sub hi.le]; exact_mod_cast this
    have h2 : n - i = n - (i + 1) + 1 := by omega
    unfold binMass
    rw [h2, pow_succ p, pow_succ (1 - p)]
    linear_combination (p ^ i * p * (1 - p) ^ (n - (i + 1)) * s) * h1 +
      (n.choose i * ((n : ℝ) - i) * p ^ i * (1 - p) ^ (n - (i + 1))) * hpq
  have hcmp : ∀ j, j + 1 ≤ s → binMass p n (k + (j + 1)) ≤ binMass p n (k - j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have h := hr k (by omega)
      have hk1 := hpos k (by omega)
      have e : ((n : ℝ) - k) * k = s * k := by rw [hn]; push_cast; ring
      rw [e] at h
      have h' : binMass p n (k + 1) * (k + 1) = binMass p n k * k := by
        have := mul_right_cancel₀ hs0.ne' (show binMass p n (k + 1) * (k + 1) * s =
          binMass p n k * k * s by linarith)
        exact this
      simp only [zero_add, Nat.sub_zero]
      have : binMass p n (k + 1) * (k + 1) ≤ binMass p n k * (k + 1) := by rw [h']; nlinarith
      exact le_of_mul_le_mul_right this (by positivity)
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have h1 := hr (k + (j + 1)) (by omega)
      have h2 := hr (k - (j + 1)) (by omega)
      have e1 : k - (j + 1) + 1 = k - j := by omega
      rw [e1] at h2
      have c1 : ((k - (j + 1) : ℕ) : ℝ) = k - (j + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [c1] at h2
      have c2 : (n : ℝ) = k + s := by rw [hn]; push_cast; ring
      rw [c2] at h1 h2
      push_cast at h1 h2
      set A := binMass p n (k + (j + 1))
      set A' := binMass p n (k + (j + 1) + 1)
      set B := binMass p n (k - j)
      set B' := binMass p n (k - (j + 1))
      have hB' : 0 < B' := hpos _ (by omega)
      have hA : 0 < A := hpos _ (by omega)
      have hjs : (j : ℝ) + 1 + 1 ≤ s := by exact_mod_cast hj
      have hsk : (s : ℝ) ≤ k := by exact_mod_cast hk
      have hj0 : (0 : ℝ) ≤ j := by positivity
      -- `A' (k+j+2) s = A (s-j-1) k` and `B (k-j) s = B' (s+j+1) k`
      have h1' : A' * ((k + j + 2) * s) = A * ((s - j - 1) * k) := by linear_combination h1
      have h2' : B * ((k - j) * s) = B' * ((s + j + 1) * k) := by linear_combination h2
      change A' ≤ B'
      have hkj : 0 < (k : ℝ) - j := by linarith
      have hsj : 0 < (s : ℝ) - j - 1 := by linarith
      have hfac : ((s : ℝ) - j - 1) * (s + j + 1) * k ^ 2 ≤ (k + j + 2) * (k - j) * s ^ 2 := by
        have e3 : ((s : ℝ) - j - 1) * (s + j + 1) = s ^ 2 - (j + 1) ^ 2 := by ring
        have e4 : ((k : ℝ) + j + 2) * (k - j) = (k + 1) ^ 2 - (j + 1) ^ 2 := by ring
        rw [e3, e4]
        have h3 : (s : ℝ) ^ 2 ≤ k ^ 2 := by gcongr
        nlinarith [mul_nonneg (sq_nonneg ((j : ℝ) + 1)) (sub_nonneg.2 h3), sq_nonneg (s : ℝ),
          mul_nonneg (sq_nonneg (s : ℝ)) hk0.le]
      have hchain : A' * ((k + j + 2) * (k - j) * s ^ 2) ≤ B' * ((k + j + 2) * (k - j) * s ^ 2) := by
        calc A' * ((k + j + 2) * (k - j) * s ^ 2) = A * ((s - j - 1) * k * ((k - j) * s)) := by
              linear_combination ((k - j) * s) * h1'
          _ ≤ B * ((s - j - 1) * k * ((k - j) * s)) := by
              refine mul_le_mul_of_nonneg_right ih (by positivity)
          _ = B' * ((s - j - 1) * (s + j + 1) * k ^ 2) := by
              linear_combination ((s - j - 1) * k) * h2'
          _ ≤ B' * ((k + j + 2) * (k - j) * s ^ 2) := mul_le_mul_of_nonneg_left hfac hB'.le
      exact le_of_mul_le_mul_right hchain (by positivity)
  -- sum the comparison
  have htot := sum_binMass p n
  have e : n + 1 = (k + 1) + s := by omega
  rw [e, Finset.sum_range_add, ← lowerTail_eq] at htot
  have hle : ∑ j ∈ Finset.range s, binMass p n (k + 1 + j) ≤ lowerTail p n k := by
    calc ∑ j ∈ Finset.range s, binMass p n (k + 1 + j)
        ≤ ∑ j ∈ Finset.range s, binMass p n (k - j) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := hcmp j (Finset.mem_range.1 hj)
          rwa [show k + 1 + j = k + (j + 1) by ring]
      _ ≤ ∑ j ∈ Finset.range (k + 1), binMass p n (k - j) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (by omega))
            fun j _ _ => (hpos _ (by omega)).le
      _ = lowerTail p n k := by
          rw [lowerTail_eq]
          simpa using Finset.sum_range_reflect (fun j => binMass p n j) (k + 1)
  linarith

/-- **The binomial median.** For `0 ≤ d ≤ 1` and `k ≥ n d`, `P(Bin(n,d) ≤ k) ≥ 1/2`. -/
theorem half_le_lowerTail {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1) {n k : ℕ} (hk : (n : ℝ) * d ≤ k) :
    1 / 2 ≤ lowerTail d n k := by
  rcases Nat.lt_or_ge k n with h | h
  · have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hdk : d ≤ (k : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
    have hk1 : (k : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast h.le) hn0.le
    refine le_trans ?_ (antitoneOn_lowerTail n k ⟨h0, h1⟩ ⟨h0.trans hdk, hk1⟩ hdk)
    obtain ⟨s, rfl⟩ : ∃ s, n = k + s + 1 := ⟨n - k - 1, by omega⟩
    rcases Nat.le_total k (s + 1) with h2 | h2
    · exact half_le_lowerTail_of_le k s h2
    · exact half_le_lowerTail_of_ge k (s + 1) (by omega) h2
  · rw [lowerTail_self d h]; norm_num

end

end OnePriceHistoryVersusEveryRisk.LongHorizon
